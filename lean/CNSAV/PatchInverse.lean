import CNSAV.PatchRecovery
import CNSAV.MixedPairing

/-! The two powers of the mesh width in the mass estimate pay for the gradient inverse inequality. -/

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

/-- Apply the existing physical inverse estimate to a quadratic
test with mass dominated by its nonnegative work. -/
theorem patch_inverse (hv : v ∈ dir Ω) (hp : VelocityShape mesh .taylorHood (rep v))
    (ref : PolynomialConstant P)
    (hm : ‖v‖^2 ≤ 32*AffinePressure.disk*h^2*R) :
    ‖grad Ω v‖^2 ≤ (2*A*P)^2*(32*AffinePressure.disk)*R := by
  obtain ⟨i,_⟩ := mesh.largest
  have ha := zero_lt_one.trans_le (mesh.shape i).one
  have hc := ref.vector.one
  have h₁ : A ≤ 2*A*P := by nlinarith
  have geom := mesh.geometry h₁ ref le_rfl
  have hi := gradient_inverse geom (dir_first Ω hv) (hp.cubic.mono (by decide))
  have hl := pow_le_pow_left₀ (mul_nonneg mesh.pos.le (norm_nonneg _)) hi 2
  rw [mul_pow,mul_pow (2*A*P)] at hl
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos mesh.pos)
  exact (hl.trans (mul_le_mul_of_nonneg_left hm (sq_nonneg _))).trans_eq (by ring)

/-- Cost of the quotient in the gradient-dominated regime. -/
noncomputable def patchCost (A P C : ℝ) :=
  (2*A*P)^2*(32*AffinePressure.disk)+(12*C)^2*(AffinePressure.disk*(recovery A)^2)

/-- The quotient cost is strictly positive under the same
hypotheses as the inverse inequality. -/
theorem patchCost_pos (ha : 1 ≤ A) (hp : 1 ≤ P) (C : ℝ) :
    0 < patchCost A P C := by
  have ha' := zero_lt_one.trans_le ha
  have hp' := zero_lt_one.trans_le hp
  have hd := disk_positive
  unfold patchCost
  positivity

/-- Combine the work estimates using a real square. No division
by a gradient norm or extra regularity of q is required. -/
theorem patch_quotient
    (hl : ‖q‖ ≤ 12*C*(h*‖gradQ Ω q‖))
    (hg : (h*‖gradQ Ω q‖)^2 ≤ AffinePressure.disk*(recovery A)^2*R)
    (hv : ‖grad Ω v‖^2 ≤ (2*A*P)^2*(32*AffinePressure.disk)*R) :
    ‖grad Ω v‖*‖q‖ ≤ patchCost A P C*R := by
  have hq := pow_le_pow_left₀ (norm_nonneg _) hl 2
  rw [mul_pow (12*C)] at hq
  have hq' := hq.trans (mul_le_mul_of_nonneg_left hg (sq_nonneg _))
  rw [patchCost,add_mul,mul_assoc ((12*C)^2)]
  nlinarith only [hv,hq',sq_nonneg (‖grad Ω v‖-‖q‖),sq_nonneg ‖grad Ω v‖,sq_nonneg ‖q‖]

end Mixed

end CNSAV.Domain
