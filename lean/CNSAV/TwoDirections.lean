import CNSAV.EdgeGradient
import CNSAV.IncidentIndices
import CNSAV.EdgeLower

/-! Two different neighboring faces control the full pressure slope of the central triangle. -/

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
namespace Mixed
open Fan
variable {l m r₁ : Fin 3} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Plane → ℝ} {p₀ : Plane}
open scoped Classical
variable {D : Set Plane} {I : Set (Fin n)} {i₁ i₂ i₃ : Fin n} {k₁ k₂ k₃ : Fin 3}
variable {G : Fin n → Plane} {p₁ p₂ : Plane} {R P : ℝ}

/-- Cost of recovering the two components on the central triangle. -/
noncomputable def middleCost (A : ℝ) := 4*A/minMoment A

/-- The cost is strictly positive for every allowed shape constant. -/
theorem middleCost_pos (ha : 1 ≤ A) : 0 < middleCost A :=
  div_pos (mul_pos (by norm_num) (zero_lt_one.trans_le ha)) (minMoment_pos ha)

/-- Two incident edges sharing an endpoint detect the full slope
with a common bound for their two moment vectors. -/
theorem middle_control (hg : ∀ k, Along (mesh.elem k) F (G k))
    (ha : m ≠ l) (hb : r₁ ≠ l) (hc : r₁ ≠ m)
    (hp : Ends (mesh.elem j) (node (mesh.elem i) m) (node (mesh.elem i) l))
    (hq : Ends (mesh.elem i₁) (node (mesh.elem i) r₁) (node (mesh.elem i) l))
    (hu : ‖momentVector (mesh.elem i) (mesh.elem j) (G i) (G j)
      (node (mesh.elem i) m) (node (mesh.elem i) l)‖ ≤ R)
    (hv : ‖momentVector (mesh.elem i) (mesh.elem i₁) (G i) (G i₁)
      (node (mesh.elem i) r₁) (node (mesh.elem i) l)‖ ≤ R) :
    h^2*‖G i‖ ≤ middleCost A*R := by
  have hs := mesh.shape i
  have hh := hs.pos
  have hd := minMoment_pos hs.one
  have hr := (norm_nonneg _).trans hu
  have h₁ := edge_increment ⟨hp.1,⟨_,rfl⟩,_,rfl⟩ hp (hg i) (hg j) hs
    (mesh.shape j) (mesh.diameter i) hu
  have h₂ := edge_increment ⟨hq.1,⟨_,rfl⟩,_,rfl⟩ hq (hg i) (hg i₁) hs
    (mesh.shape i₁) (mesh.diameter i) hv
  have h₃ : ∀ k, ‖⟪G i,node (mesh.elem i) k-node (mesh.elem i) l⟫‖ ≤
      R/(minMoment A*h) := by
    intro k
    rcases exhaustive ha hc hb k with e|e|e
    · exact e.symm ▸ h₁
    · rw [e,sub_self,inner_zero_right,norm_zero]
      positivity
    exact e.symm ▸ h₂
  rw [sq,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (span_bound hs (by positivity) h₃) hh.le).trans_eq
    (by unfold middleCost; field_simp)

end Mixed

end CNSAV.Domain
