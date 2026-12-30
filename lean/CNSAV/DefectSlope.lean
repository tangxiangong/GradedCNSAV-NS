import CNSAV.SpectralJump
import CNSAV.EventuallyBoundedIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! First moments from shrinking finite differences, with no differentiation of a singular kernel. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
open scoped FourierTransform ComplexConjugate
namespace Potential
variable {x y z p t ξ : Plane} {a b c r s d A B C M : ℝ}
    {f g : SchwartzMap Plane ℂ} {φ ψ : Plane → ℝ} {v w : Whole Plane} {j : Fin 2}
variable {F H : Fin 2 → SchwartzMap Plane ℂ} {u : Plane → Plane} {i : Fin 2}

/-- A quarter-period restriction suffices for the linear lower bound on one mode. -/
theorem small_lower (ha : |2*Real.pi*a| ≤ Real.pi/2) : |a| ≤ ‖1-wave a‖ := by
  have hi := Complex.abs_im_le_norm (1-wave a)
  rw [Complex.sub_im,Complex.one_im,zero_sub,abs_neg,wave,Real.fourierChar_apply,
    Complex.exp_ofReal_mul_I_im] at hi
  have h := (Real.mul_abs_le_abs_sin ha).trans hi
  rw [abs_mul,abs_of_pos (show 0 < 2*Real.pi by positivity),
    ← mul_assoc,show 2/Real.pi*(2*Real.pi)=4 by field_simp; ring] at h
  rw [wave,Real.fourierChar_apply]
  linarith [abs_nonneg a]

/-- For fixed frequency, sufficiently short displacements bound the squared
directional moment from below. The scale may depend on the frequency. -/
theorem eventual_lower (j : Fin 2) (ξ : Plane) :
    ∀ᶠ n in atTop, (ξ j)^2 ≤ ‖defect (radiusSeq n • axis j) ξ‖^2/(radiusSeq n)^2 := by
  have ht := tendsto_nhds_of_tendsto_nhdsWithin radiusSeq_limit
  have hu : Tendsto (fun n => |2*Real.pi* -(radiusSeq n*ξ j)|) atTop (𝓝 0) := by
    simpa using (((ht.mul_const (ξ j)).neg).const_mul (2*Real.pi)).abs
  filter_upwards [hu.eventually (gt_mem_nhds (by positivity : 0 < Real.pi/2))] with n hn
  have he : ⟪radiusSeq n • axis j,ξ⟫=radiusSeq n*ξ j := by
    simp [axis,PiLp.inner_apply,mul_comm]
  have hp := radiusSeq_pos n
  have h := small_lower (le_of_lt hn)
  rw [abs_neg,abs_mul,abs_of_pos hp] at h
  rw [le_div_iff₀ (by positivity),mul_comm,← mul_pow,defect,he]
  simpa only [mul_pow,sq_abs] using pow_le_pow_left₀ (by positivity) h 2

/-- Spectral integrability for a fixed shift, before dividing by its squared length. -/
theorem shifted_mass (f : SchwartzMap Plane ℂ) (p : Plane) :
    Integrable (fun ξ => ‖defect p ξ‖^2*‖f ξ‖^2) := by
  have hd : Continuous (fun ξ => defect p ξ) :=
    continuous_const.sub (wave_continuous.comp (continuous_const.inner continuous_id).neg)
  refine ((finite_mass f).const_mul ((2:ℝ)^2)).mono'
    ((hd.norm.pow 2).mul (f.continuous.norm.pow 2)).aestronglyMeasurable ?_
  filter_upwards with ξ
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (defect_two _ _) 2)
    (sq_nonneg _)

/-- A uniform bound on directional difference quotients passes to the
corresponding Fourier moment by Fatou's lemma. -/
theorem directional (hc : 0 ≤ C) (j : Fin 2)
    (h : ∀ s : ℝ, 0 < s → gap f (s • axis j) ≤ s^2*C) :
    Integrable (fun ξ => (ξ j)^2*‖f ξ‖^2) ∧ (∫ ξ, (ξ j)^2*‖f ξ‖^2) ≤ C := by
  let G := fun n ξ => ‖defect (radiusSeq n • axis j) ξ‖^2*‖f ξ‖^2/(radiusSeq n)^2
  have h₁ : Continuous (fun ξ : Plane => ξ j) := by fun_prop
  refine eventual_integral_bound (F := G) hc
    ((h₁.pow 2).mul (f.continuous.norm.pow 2)).aestronglyMeasurable (fun _ => by positivity)
    (fun n => (shifted_mass f _).div_const _) (fun _ _ => by unfold G; positivity) ?_ ?_
  · intro n
    have hp := radiusSeq_pos n
    unfold G
    rw [integral_div,← difference_square,div_le_iff₀ (by positivity),mul_comm C]
    exact h _ hp
  filter_upwards with ξ
  apply le_liminf_of_le (by isBoundedDefault)
  filter_upwards [eventual_lower j ξ] with n hn
  apply ENNReal.ofReal_le_ofReal
  simpa only [G,div_mul_eq_mul_div] using mul_le_mul_of_nonneg_right hn (sq_nonneg ‖f ξ‖)

end Potential

end CNSAV.Domain
