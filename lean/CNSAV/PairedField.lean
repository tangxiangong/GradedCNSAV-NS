import CNSAV.DiagonalField

/-! Representation of the corrected Taylor–Hood test and the pressure gradient on the same oriented tiles. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
variable {i j k m n : ℕ} {x y z : Plane} {r s t a b c : ℝ} {φ ψ : Plane → ℝ}
    {T : Triangle} {Ω : Polygon}
namespace Tile
variable {u v : Tile m} {l : Fin 3}
open Domain.Mixed FEM.Fan
variable {g : Tile m → Plane} {Y : Plane → ℝ} {q : Scalar box} {w : Velocity box}

/-- The actual mass representatives used to measure both cost and
pairing agree with their explicit polynomial pieces on every open tile. -/
structure Representation (q : Scalar box) (w : Velocity box) (Y : Plane → ℝ)
    (g : Tile m → Plane) : Prop where
  /-- Pressure increments along every edge of each triangle. -/
  slope : ∀ u, Along u.triangle Y (g u)
  /-- Actual constant pressure gradient of the weak derivative. -/
  gradient : ∀ u, (fun x => gradQ box q x) =ᵐ[volume.restrict (interior u.triangle.cell)]
    (fun _ => g u)
  /-- Actual velocity field of the mixed test. -/
  field : ∀ u, (fun x => w x) =ᵐ[volume.restrict (interior u.triangle.cell)] paired Y g u

/-- Every continuous affine pressure on these triangles has a corrected
no-slip quadratic velocity using the same globally defined pressure data. -/
theorem paired_test (hm : 0 < m) (hq : AffineScalar (mesh hm) q) :
    ∃ w ∈ dir box, VelocityShape (mesh hm) .taylorHood (rep w) ∧
      ∃ (Y : Plane → ℝ) (g : Tile m → Plane), Representation q w Y g := by
  obtain ⟨Y,G,hG⟩ := continuous_data hq
  let g : Tile m → Plane := G ∘ (enumerate m).symm
  let f := fun x => edges (mesh hm) Y x+patch g x
  have he (i) : EqOn f (paired Y g (enumerate m i)) ((mesh hm).elem i).cell := by
    intro x hx
    exact congrArg₂ (·+·) (edges_cell (mesh hm) Y i hx) (patch_eq (u := enumerate m i) g hx)
  have hz (x) (hx : x ∉ box.region) : f x=0 := by simp [f,edges_zero _ Y hx,patch_zero g hx]
  obtain ⟨w,hw,hp⟩ := glued_velocity (mesh hm)
    (fun i => (paired_poly Y g (enumerate m i)).smooth) he hz
  refine ⟨w,hw,?_,Y,g,?_,?_,?_⟩
  · intro i j
    exact ⟨_,paired_poly Y g (enumerate m i) j,
      (hp i).mono fun _ h => congrArg (fun z : Plane => z j) h⟩
  · intro u
    obtain ⟨i,rfl⟩ := (enumerate m).surjective u
    rw [show g (enumerate m i)=G i by simp [g]]
    exact (hG i).2
  · intro u
    obtain ⟨i,rfl⟩ := (enumerate m).surjective u
    rw [show g (enumerate m i)=G i by simp [g]]
    exact (cell_rep (mesh hm) (gradQ box q) i).symm.trans (hG i).1
  · intro u
    obtain ⟨i,rfl⟩ := (enumerate m).surjective u
    exact (cell_rep (mesh hm) w i).symm.trans (hp i)

end Tile

end CNSAV.Experiment
