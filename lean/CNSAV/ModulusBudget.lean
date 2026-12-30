import CNSAV.ModulusTrial
import CNSAV.ModulusIntegral

/-! Upper K-integral estimate with separate mass and first-difference coefficients. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace Upper
variable {r s d M C : ℝ} {p t : Plane} {k : Plane → ℝ} {x y : Whole Plane}
open Scale

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {L : Couple V} {v : V} {J : ℝ → ℝ} {A m b : ℝ}

/-- Integrate a comparison with the scalar mass trial and a separately
integrable difference term. The coefficient is common to all fields. -/
theorem integrate (hr : r ∈ Ioo (0:ℝ) 1) (ha : 0 ≤ A) (hc : 0 ≤ C) (hm : 0 ≤ M)
    (h₁ : 0 ≤ m) (h₂ : 0 ≤ b) (hi : IntegrableOn J (Ioi 0))
    (he : (∫ d in Ioi (0:ℝ), J d) ≤ M*b^2)
    (h : ∀ d ∈ Ioi (0:ℝ), L.integrand v r d ≤
      A*m^2*(Scale.weight r d*(d^2*1/(1+d^2*1)))+C*J d) :
    L.Budget v r (Real.sqrt (A*normal r+C*M)*(m+b)) := by
  let F := fun d => A*m^2*(Scale.weight r d*(d^2*1/(1+d^2*1)))+C*J d
  have hF : IntegrableOn F (Ioi 0) :=
    ((scalar_integrable hr zero_lt_one).const_mul _).add (hi.const_mul _)
  have hu : IntegrableOn (L.integrand v r) (Ioi 0) := by
    apply Integrable.mono' hF (L.measurable v r)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with d hd
    rw [Real.norm_of_nonneg (show 0 ≤ L.integrand v r d from
      mul_nonneg (weight_nonneg r hd) (L.nonneg v d))]
    exact h d hd
  refine ⟨hu,(setIntegral_mono_on hu hF measurableSet_Ioi h).trans ?_⟩
  have hn := normal_pos hr
  unfold F
  rw [integral_add ((scalar_integrable hr zero_lt_one).const_mul _) (hi.const_mul _),
    integral_const_mul,scalar_integral hr zero_lt_one,Real.one_rpow,mul_one,integral_const_mul,
    mul_pow,Real.sq_sqrt (by positivity),add_mul]
  refine add_le_add ?_ ((mul_le_mul_of_nonneg_left he hc).trans ?_)
  · rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₁
      (le_add_of_nonneg_right h₂) _) (by positivity)
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₂
      (le_add_of_nonneg_left h₁) _) (by positivity)

/-- Full-plane real interpolation from the intrinsic norm, independent
of any boundary extension and valid for every order strictly between zero and one. -/
theorem plane_budget (hr : r ∈ Ioo (0:ℝ) 1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ (wholeLow r).space, wholeCouple.Budget x r
      (A*(wholeLow r).size x) := by
  obtain ⟨C,hc,h⟩ := majorant
  have hp := hr.1
  refine ⟨Real.sqrt (3*normal r+C*(2+2*r)⁻¹),Real.sqrt_nonneg _,?_⟩
  intro x hx
  obtain ⟨hi,he⟩ := disk_integral hp hx
  exact integrate hr (by norm_num : (0:ℝ) ≤ 3) hc (by positivity)
    (norm_nonneg x) (norm_nonneg _) hi he (h r x)

end Upper

end CNSAV.Domain
