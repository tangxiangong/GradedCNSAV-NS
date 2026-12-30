import CNSAV.ClassicalElements
import CNSAV.VertexInterpolation

/-! Identification of the continuous mean-zero piecewise affine space, including pressure values on the polygon boundary. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {x y z c : Plane} {φ : Plane → ℝ} {f : Plane → Plane}
    {s t a C : ℝ} {p q : Scalar Ω} {u v : Velocity Ω} {B : Radii Ω}
variable {n : ℕ} {h A κ : ℝ} {mesh : Triangulation Ω n h A}
    {T U : Triangle} {i j : Fin n} {ψ : Plane → ℝ} {r d M : ℝ}
    {b g w : Plane} {e : Element} {k : Plane → ℝ}
namespace Conforming
open Domain.Mixed
variable {l : Level Ω A e} {a₁ : Fin 2}

/-- Construct a continuous representative on the polygon closure with
the same affine formulas on all closed elements as in the mass space. -/
theorem pressure_iff :
    AffineScalar mesh q ∧ q ∈ meanZero Ω ↔ PressureForm mesh q := by
  classical
  constructor
  · rintro ⟨hq,hm⟩
    choose G c h using local_data hq
    let F := fun x => if hx : ∃ i, x ∈ (mesh.elem i).cell then
      ⟪G hx.choose,x⟫+c hx.choose else 0
    have he (i) : EqOn F (fun x => ⟪G i,x⟫+c i) (mesh.elem i).cell := by
      intro x hx
      have ho : ∃ i, x ∈ (mesh.elem i).cell := ⟨i,hx⟩
      rw [show F x=_ from dif_pos ho]
      exact agrees hq (h _) (h i) ho.choose_spec hx
    have hc (i) : Continuous (fun x => ⟪G i,x⟫+c i) := by fun_prop
    refine ⟨hm,F,?_,?_,?_⟩
    · rw [← mesh.cover]
      exact (locallyFinite_of_finite _).continuousOn_iUnion
        (fun i => (mesh.elem i).compact.isClosed) fun i =>
          (hc i).continuousOn.congr (he i)
    · apply cells_ae mesh
      intro i
      filter_upwards [ae_restrict_mem isOpen_interior.measurableSet,(h i).formula,
        cell_rep mesh q i] with x hx h₁ h₂
      exact (he i (interior_subset hx)).trans (h₁.symm.trans h₂)
    · intro i
      obtain ⟨ψ,hψ,hp⟩ := hq.2 i
      exact ⟨ψ,hψ,(he i).trans (closed_identity (hc i) hψ.smooth.continuous
        ((h i).formula.symm.trans hp))⟩
  · rintro ⟨hm,φ,_,he,hp⟩
    choose p hs h using hp
    have he' (i) : rep q =ᵐ[volume.restrict (interior (mesh.elem i).cell)] p i := by
      filter_upwards [ae_restrict_mem isOpen_interior.measurableSet,
        cell_rep mesh q i,ae_restrict_of_ae_restrict_of_subset (mesh.inside i) he] with x hx hu hv
      exact (hu.trans hv.symm).trans (h i (interior_subset hx))
    exact ⟨⟨glued_first (fun i => (hs i).smooth) h (by simp) he',
      fun i => ⟨_,hs i,he' i⟩⟩,hm⟩

end Conforming

end CNSAV.Domain
