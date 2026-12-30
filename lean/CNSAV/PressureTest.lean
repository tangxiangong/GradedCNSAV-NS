import CNSAV.PressureRows

/-! A continuous divergence test for mean-zero pressures derived from the L² estimate for conjugate pairs. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {x y z c : Plane} {φ : Plane → ℝ} {f : Plane → Plane}
    {s t a C : ℝ} {p q : Scalar Ω} {u v : Velocity Ω} {B : Radii Ω}
variable {w z₀ : Scalar Ω} {i j : Fin 2} {ψ : Plane → ℝ}
    {R M D L K t₀ b d r : ℝ} {X Y : Whole ℝ} {S : Set Plane}
namespace Conjugacy

/-- The energy identity and the diagonal trace bound control the cost
of the unscaled Riesz representative by twice the pressure norm. -/
theorem energy_upper (h : ‖grad Ω u‖^2=⟪divergence Ω u,q⟫) :
    ‖grad Ω u‖ ≤ 2*‖q‖ := by
  rcases (norm_nonneg (grad Ω u)).eq_or_lt with he|he
  · rw [← he]
    positivity
  have h₁ := (real_inner_le_norm (divergence Ω u) q).trans
    (mul_le_mul_of_nonneg_right (trace_bound _) (norm_nonneg _))
  apply le_of_mul_le_mul_left _ he
  rw [← sq,h]
  exact h₁.trans_eq (by ring)

/-- A uniform Cauchy–Riemann estimate yields a normalized divergence
test. The same coefficient serves all mean-zero pressures. -/
theorem continuous_test (ht : Estimate Ω C) (hc : 0 ≤ C) :
    Mixed.ContinuousTest Ω ((2*C+2)^2*2) := by
  intro q hm
  obtain ⟨p,hp⟩ := solve q 0
  obtain ⟨w,hw⟩ := solve q 1
  have he := trial_energy hp hw
  refine ⟨(2*C+2)^2 • trial p w,(dir Ω).smul_mem _ (trial_dir hp.1 hw.1),?_,?_⟩
  · rw [map_smul,norm_smul,Real.norm_of_nonneg (sq_nonneg _),mul_assoc]
    exact mul_le_mul_of_nonneg_left (energy_upper he) (sq_nonneg _)
  · rw [map_smul,real_inner_smul_left,← he,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (trial_stable ht hc hm hp hw) _

end Conjugacy

end CNSAV.Domain
