import CNSAV.QuadraticK
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation

/-! Evaluation of the quadratic K integral. A scalar change of variables
reduces the normalization to mathlib's integral formula for real powers.
All sums are finite, with no uniform bound on the number of modes. -/

namespace CNSAV.Scale
open Set
open scoped RealInnerProductSpace BigOperators

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
    (J : H ≃L[ℝ] V) {s r ℓ p d c : ℝ}
open MeasureTheory

/-- Positive scalar multiplying the squared spectral norm at orders ℓ+r. -/
noncomputable def normal (r : ℝ) :=
  (∫ x in Ioi (0:ℝ), Real.rpowIntegrand₀₁ r x 1)/2

/-- Interpolation weight including the differential dd/d. -/
noncomputable def weight (r d : ℝ) := d^(-2*r-1)

/-- Positivity of the common factor for real interpolation. -/
theorem normal_pos (hr : r ∈ Ioo (0:ℝ) 1) : 0 < normal r :=
  half_pos (Real.integral_rpowIntegrand₀₁_one_pos hr)

/-- The weight agrees with the form d^(-2r)/d on the integration domain. -/
theorem weight_eq (r : ℝ) (hd : 0 < d) : weight r d=d^(-2*r)/d :=
  Real.rpow_sub_one hd.ne' _

/-- Nonnegativity of the interpolation weight at a positive length. -/
theorem weight_nonneg (r : ℝ) (hd : 0 < d) : 0 ≤ weight r d :=
  Real.rpow_nonneg hd.le _

private theorem transform {x : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) (hx : 0 < x) (hd : 0 < d) :
    weight r d*(d^2*x/(1+d^2*x)) =
      (|(-2:ℝ)| * d^((-2:ℝ)-1)) • Real.rpowIntegrand₀₁ r (d^(-2:ℝ)) x/2 := by
  rw [Real.rpowIntegrand₀₁_eq_pow_div hr (by positivity) hx.le,smul_eq_mul,
    ← Real.rpow_mul hd.le]
  have he : d^((-2:ℝ)-1)*d^((-2:ℝ)*(r-1))=weight r d := by
    rw [← Real.rpow_add hd,show (-2:ℝ)-1+ -2*(r-1)= -2*r-1 by ring]
    rfl
  rw [← he,Real.rpow_neg hd.le (2:ℝ),Real.rpow_two,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  field_simp

/-- Scalar evaluation by the substitution t = d⁻². -/
theorem scalar_integral {x : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) (hx : 0 < x) :
    (∫ d in Ioi (0:ℝ), weight r d*(d^2*x/(1+d^2*x)))=normal r*x^r := by
  rw [setIntegral_congr_fun measurableSet_Ioi (fun d hd => transform hr hx hd),
    integral_div,integral_comp_rpow_Ioi (fun t => Real.rpowIntegrand₀₁ r t x) (by norm_num : (-2:ℝ) ≠ 0),
    Real.integral_rpowIntegrand₀₁_eq_rpow_mul_const hr hx.le,normal]
  ring

/-- Integrability of a single mode. The positive integral rules out
mathlib's default zero value for a nonintegrable function. -/
theorem scalar_integrable {x : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) (hx : 0 < x) :
    IntegrableOn (fun d => weight r d*(d^2*x/(1+d^2*x))) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [scalar_integral hr hx]
  exact (mul_pos (normal_pos hr) (Real.rpow_pos_of_pos hx _)).ne'

private theorem expand (ℓ r : ℝ) (v : V) :
    (fun d => weight r d*ksq J ℓ d v)=
      fun d => ∑ i, (eig J i^ℓ*((modes J).repr v i)^2)*
        (weight r d*(d^2*eig J i/(1+d^2*eig J i))) := by
  funext d
  rw [ksq,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Integrability of the discrete interpolation norm at orders ℓ+r. -/
theorem k_integrable (ℓ : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) (v : V) :
    IntegrableOn (fun d => weight r d*ksq J ℓ d v) (Ioi 0) := by
  rw [expand]
  exact integrable_finset_sum _ (fun i _ => (scalar_integrable hr (eig_pos J i)).const_mul _)

/-- Exact evaluation of the full K integral including its normalization. -/
theorem k_integral (ℓ : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) (v : V) :
    (∫ d in Ioi (0:ℝ), weight r d*ksq J ℓ d v)=normal r*‖power J (ℓ+r) v‖^2 := by
  rw [expand,integral_finset_sum _ (fun i _ =>
    (scalar_integrable hr (eig_pos J i)).const_mul _),squared,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul,scalar_integral hr (eig_pos J i),Real.rpow_add (eig_pos J i)]
  ring

/-- Linear realization in the mass space of the interpolated norm
defined in the paper at order ℓ+r. -/
noncomputable def fractional (ℓ r : ℝ) : V →ₗ[ℝ] V :=
  Real.sqrt (normal r) • power J (ℓ+r)

/-- Definition by the K integral recovered exactly, with no equivalence
constants depending on the discrete space. -/
theorem fractional_sq (ℓ : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) (v : V) :
    ‖fractional J ℓ r v‖^2=∫ d in Ioi (0:ℝ), weight r d*ksq J ℓ d v := by
  rw [fractional,LinearMap.smul_apply,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow,Real.sq_sqrt (normal_pos hr).le,k_integral J ℓ hr]

end CNSAV.Scale
