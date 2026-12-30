import CNSAV.TileTrace

/-! A conforming quadratic correction on every shared diagonal of the actual trial mesh. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
variable {i j k m n : ℕ} {x y z : Plane} {r s t a b c : ℝ} {φ ψ : Plane → ℝ}
    {T : Triangle} {Ω : Polygon}
namespace Tile
variable {u v : Tile m} {l : Fin 3}
open Domain.Mixed FEM.Fan
variable {g : Tile m → Plane} {Y : Plane → ℝ} {q : Scalar box} {w : Velocity box}

/-- Local correction determined by the sum of the two pressure gradients. -/
noncomputable def diagonal (g : Tile m → Plane) (u : Tile m) (x : Plane) :=
  u.weight x • ((size m)^2 • (g u+g u.partner))

/-- The trace is single valued, including on the edges between different
parallelograms and at the endpoints of a diagonal. -/
theorem diagonal_eq (g : Tile m → Plane) (hx : x ∈ u.triangle.cell)
    (hy : x ∈ v.triangle.cell) : diagonal g u x=diagonal g v x := by
  by_cases h : u.i=v.i ∧ u.j=v.j
  · have hw : u.weight x=v.weight x := by
      rw [weight_min hx,weight_min hy,offset,offset,h.1,h.2]
    have hg : g u+g u.partner=g v+g v.partner := by
      obtain ⟨i,j,b⟩ := u
      obtain ⟨k,l,c⟩ := v
      change i=k ∧ j=l at h
      obtain ⟨rfl,rfl⟩ := h
      cases b <;> cases c <;> simp [partner,add_comm]
    rw [diagonal,diagonal,hw,hg]
  have hu : u.weight x=0 := by
    by_contra hn
    exact h (same_pair hx hy hn)
  have hv : v.weight x=0 := by
    by_contra hn
    obtain ⟨h₁,h₂⟩ := same_pair hy hx hn
    exact h ⟨h₁.symm,h₂.symm⟩
  simp [diagonal,hu,hv]

/-- Extend the correction by zero outside all closed cells. -/
noncomputable def patch (g : Tile m → Plane) (x : Plane) : Plane := by
  classical
  exact if h : ∃ u : Tile m, x ∈ u.triangle.cell then diagonal g h.choose x else 0

/-- The restriction is the chosen polynomial on every closed triangle. -/
theorem patch_eq (g : Tile m → Plane) (hx : x ∈ u.triangle.cell) :
    patch g x=diagonal g u x := by
  have h : ∃ u : Tile m, x ∈ u.triangle.cell := ⟨u,hx⟩
  rw [patch,dif_pos h]
  exact diagonal_eq _ h.choose_spec hx

/-- The correction contributes no trace on the physical boundary. -/
theorem patch_zero (g : Tile m → Plane) (hx : x ∉ box.region) : patch g x=0 := by
  rw [patch]
  split
  · rename_i h
    rw [diagonal,weight_zero h.choose_spec hx,zero_smul]
  · rfl

/-- The edge test together with the diagonal correction. -/
noncomputable def paired (Y : Plane → ℝ) (g : Tile m → Plane) (u : Tile m) (x : Plane) :=
  edgeTest box u.triangle Y x+diagonal g u x

/-- Both summands lie in the Taylor–Hood velocity space. -/
theorem paired_poly (Y : Plane → ℝ) (g : Tile m → Plane) (u : Tile m) :
    PolyField 2 (paired Y g u) := by
  intro j
  simp only [paired,diagonal,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  exact (edge_poly box u.triangle Y j).add
    (((u.triangle.coordinate_poly 0).mul (u.triangle.coordinate_poly 1)).mul
      (FEM.Polynomial.constant _))

end Tile

end CNSAV.Experiment
