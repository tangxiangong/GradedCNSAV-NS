import CNSAV.PaperData
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! A weighted endpoint average compared with the exact integral mean.
The estimates apply in the mass, gradient and discrete Stokes norms by
using the corresponding velocity curve. -/
namespace CNSAV.Paper
open Set MeasureTheory

section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- Taylor bound for a weighted endpoint value. L₁ bounds the derivative
at the left endpoint, L₂ the second derivative over the interval. The
weight defect is retained separately so the estimate also covers CN. -/
theorem weighted_mean_error (v v' v'' : ℝ → V) (M : V)
    {a b θ L₁ L₂ : ℝ} (hab : a < b) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hL₂ : 0 ≤ L₂) (der : ∀ x ∈ Icc a b, HasDerivAt v (v' x) x)
    (der' : ∀ x ∈ Icc a b, HasDerivAt v' (v'' x) x)
    (first : ‖v' a‖ ≤ L₁) (second : ∀ x ∈ Icc a b, ‖v'' x‖ ≤ L₂)
    (mean : (∫ x in a..b, v x)=(b-a) • M) :
    ‖θ • v b+(1-θ) • v a-M‖ ≤ 2*L₂*(b-a)^2+|θ-1/2| * (b-a)*L₁ := by
  have hk := sub_pos.mpr hab
  let w := fun x : ℝ => v x-x • v' a
  have diff (x : ℝ) (hx : x ∈ Icc a b) :
      HasDerivWithinAt w (v' x-v' a) (Icc a b) x := by
    have h := (der x hx).sub ((hasDerivAt_id' x).smul_const (v' a))
    simpa only [w,Pi.sub_def,one_smul] using h.hasDerivWithinAt (s := Icc a b)
  have dnorm (x : ℝ) (hx : x ∈ Ico a b) : ‖v' x-v' a‖ ≤ L₂*(b-a) := by
    have bound := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun y hy => (der' y hy).hasDerivWithinAt)
      (fun y hy => second y (Ico_subset_Icc_self hy)) x (Ico_subset_Icc_self hx)
    exact bound.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2.le a) hL₂)
  have remainder (x : ℝ) (hx : x ∈ Icc a b) : ‖w x-w a‖ ≤ L₂*(b-a)^2 := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment' diff dnorm x hx
    apply (h.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 a)
      (mul_nonneg hL₂ hk.le))).trans_eq
    ring
  let R := ∫ x in a..b, w x-w a
  have hR : ‖R‖ ≤ L₂*(b-a)^2*(b-a) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (f := fun x => w x-w a) (C := L₂*(b-a)^2) (fun x hx => by
        rw [uIoc_of_le hab.le] at hx
        exact remainder x (Ioc_subset_Icc_self hx))
    rwa [abs_of_pos hk] at h
  have hv : IntervalIntegrable v volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab.le]
    exact fun x hx => (der x hx).continuousAt.continuousWithinAt
  have hu : IntervalIntegrable (fun x : ℝ => x • v' a) volume a b :=
    (continuous_id.smul continuous_const).intervalIntegrable a b
  have hw : IntervalIntegrable w volume a b := hv.sub hu
  have id : (b-a) • (θ • v b+(1-θ) • v a-M) =
      ((b-a)*θ) • (w b-w a)-R+((θ-1/2)*(b-a)^2) • v' a := by
    unfold R
    rw [intervalIntegral.integral_sub hw intervalIntegrable_const,intervalIntegral.integral_const]
    unfold w
    rw [intervalIntegral.integral_sub hv hu,mean,intervalIntegral.integral_smul_const,integral_id]
    module
  have hb := remainder b (right_mem_Icc.mpr hab.le)
  have hmul : (b-a)*θ ≤ b-a := mul_le_of_le_one_right hk.le hθ'
  apply le_of_mul_le_mul_left _ hk
  rw [show (b-a)*‖θ • v b+(1-θ) • v a-M‖=‖(b-a) • (θ • v b+(1-θ) • v a-M)‖ by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hk],id]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_sub_le _ _) le_rfl).trans
  simp only [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos hk,abs_of_nonneg hθ,abs_pow]
  have firstTerm := mul_le_mul hmul hb (norm_nonneg _) hk.le
  have lastTerm := mul_le_mul_of_nonneg_left first (show 0 ≤ |θ-1/2| * (b-a)^2 by positivity)
  linarith only [firstTerm,lastTerm,hR]

end

/-- On a regular step the velocity weight differs from one half by
at most half of the ratio of the step length to the right node. -/
theorem regular_weight_offset (cut : ℕ) {t : ℕ → ℝ} {n : ℕ}
    (lo : 2 ≤ n) (hs : 0 ≤ t n) (ht : t n < t (n+1)) :
    |velocityWeight cut t n-1/2| ≤ (t (n+1)-t n)/(2*t (n+1)) := by
  have h := ((weights_bounds cut hs ht).1).1
  have hp := hs.trans_lt ht
  rw [abs_of_nonneg (sub_nonneg.mpr h),velocityWeight]
  split
  · have e := weightedTheta_jump_regular lo hs ht
    have b := div_le_div_of_nonneg_left (sub_nonneg.mpr ht.le) hp
      (le_add_of_nonneg_right hs)
    rw [show (t (n+1)-t n)/(2*t (n+1))=((t (n+1)-t n)/t (n+1))/2 by ring]
    linarith only [e,b]
  · rw [sub_self]
    exact div_nonneg (sub_nonneg.mpr ht.le) (by positivity)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Scaling the Taylor bound with the two Stokes derivative estimates
gives precisely the square of the local mesh ratio. -/
theorem weighted_stokes_mean (v v' v'' : ℝ → V) (M : V)
    {cut n : ℕ} {t : ℕ → ℝ} {R : ℝ}
    (lo : 2 ≤ n) (hs : 0 ≤ t n) (ht : t n < t (n+1)) (hR : 0 ≤ R)
    (der : ∀ x ∈ Icc (t n) (t (n+1)), HasDerivAt v (v' x) x)
    (der' : ∀ x ∈ Icc (t n) (t (n+1)), HasDerivAt v' (v'' x) x)
    (first : ‖v' (t n)‖ ≤ R/(t (n+1))^2)
    (second : ∀ x ∈ Icc (t n) (t (n+1)), ‖v'' x‖ ≤ R/(t (n+1))^3)
    (mean : (∫ x in (t n)..(t (n+1)), v x)=(t (n+1)-t n) • M) :
    (t (n+1))^2*‖stage (velocityWeight cut t n) (v (t (n+1))) (v (t n))-M‖^2 ≤
      (3*R)^2*(((t (n+1)-t n)/t (n+1))^2)^2 := by
  have hp := hs.trans_lt ht
  have hk := sub_pos.mpr ht
  have hθ := (weights_bounds cut hs ht).1
  have h := weighted_mean_error v v' v'' M ht (by linarith only [hθ.1]) hθ.2
    (div_nonneg hR (by positivity)) der der' first second mean
  have hc := regular_weight_offset cut lo hs ht
  have hd := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hk.le)
    (div_nonneg hR (show 0 ≤ (t (n+1))^2 by positivity))
  have hm : t (n+1)*‖stage (velocityWeight cut t n) (v (t (n+1))) (v (t n))-M‖ ≤
      3*R*((t (n+1)-t n)/t (n+1))^2 := by
    unfold stage
    apply (mul_le_mul_of_nonneg_left (h.trans (add_le_add le_rfl hd)) hp.le).trans
    field_simp
    linarith only [hR]
  rw [← mul_pow,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hm 2

end CNSAV.Paper
