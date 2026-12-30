import CNSAV.AveragePower
import CNSAV.SmoothRadii

/-! Uniform derivative bound at every positive scale from the intrinsic fractional norm. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace Upper
variable {r s d M C : ℝ} {p t : Plane} {k : Plane → ℝ} {x y : Whole Plane}
variable {a b c P D : ℝ} {G : Whole Tensor}
open Critical

/-- The scale exponent in the supercritical embedding is precisely
one less than the fractional order, with no exponent loss. -/
theorem power_scale (hr : r ∈ Ioo (0:ℝ) 1) (hs : 0 < s) (hm : 0 ≤ M) (hb : 0 ≤ b) :
    (s^(r-1)*(M^((power r)⁻¹)*b))^power r = s⁻¹^2*M*b^power r := by
  have hp : 0 < power r := lt_trans (by norm_num) (two_lt hr)
  have he : (r-1)*power r= -2 := by linarith only [balance hr]
  rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity) hb,
    ← Real.rpow_mul hs.le,he,Real.rpow_neg hs.le,Real.rpow_two,inv_pow,
    ← Real.rpow_mul hm,inv_mul_cancel₀ hp.ne',Real.rpow_one,mul_assoc]

/-- The scaled kernel turns the critical finite exponent bound for
the weak gradient into a uniform Lipschitz bound on the average. -/
theorem slope (hr : r ∈ Ioo (0:ℝ) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ (wholeHigh r).space, ∀ s : ℝ, 0 < s → ∀ t,
      ‖fderiv ℝ (convolve (scaledDensity s) x) t‖ ≤
        s^(r-1)*(C*(wholeHigh r).size x) := by
  obtain ⟨M,hm,hM⟩ := density_bound
  obtain ⟨c,hc⟩ := full_density
  have ha : 0 ≤ cost r c := Real.sqrt_nonneg _
  refine ⟨2*(M^((power r)⁻¹)*cost r c),by positivity,?_⟩
  intro x hx s hs t
  have a := scaled_density hs
  apply (jacobian_op _ _).trans
  rw [a.toKernel.move_derivative hx.1]
  obtain ⟨hi,he⟩ := power_integral hr hc (v := wholeGradient x) hx.2
  have hd (p : Plane) : ‖scaledDensity s p‖ ≤ s⁻¹^2*M := by
    rw [scaledDensity,Pi.smul_apply,norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hM _) (sq_nonneg _)
  have hx' := (wholeHigh r).nonneg x
  have hp : 1 ≤ power r := le_trans (by norm_num) (two_lt hr).le
  rw [show s^(r-1)*(2*(M^((power r)⁻¹)*cost r c)*(wholeHigh r).size x)=
    2*(s^(r-1)*(M^((power r)⁻¹)*(cost r c*(wholeHigh r).size x))) by ring]
  refine average_power a hd hp (by positivity) hi ?_ t
  rw [power_scale hr hs hm (by positivity)]
  refine mul_le_mul_of_nonneg_left (he.trans ?_) (by positivity)
  apply Real.rpow_le_rpow (mul_nonneg ha ((fractionalClass Tensor volume r).nonneg _))
    _ (by linarith)
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg x)) ha

end Upper

end CNSAV.Domain
