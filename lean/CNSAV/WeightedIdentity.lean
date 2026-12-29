import CNSAV.Discrete
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! A common identity for the powers 1, p and 2. The weighted stage
is characterized by (b+a)W = b u + a v. -/
namespace CNSAV.Weights
open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The coefficient of the stage gradient is the increment of the squared
weight. In particular it vanishes on the entire CN interval. -/
theorem gradient_identity {a b : ℝ} (ha : 0 < a) (hb : a ≤ b) (u v W : H)
    (hw : (b+a) • W=b • u+a • v) :
    2*b*a*⟪u-v,W⟫ = b^2*‖u‖^2-a^2*‖v‖^2-(b^2-a^2)*‖W‖^2 := by
  have hsum : 0 < b+a := by linarith
  have h₁ := congrArg (fun x : H => ⟪u-v,x⟫) hw
  have h₂ := congrArg (fun x : H => ‖x‖^2) hw
  simp only [inner_add_right,inner_sub_left,real_inner_smul_right,real_inner_self_eq_norm_sq,
    real_inner_comm v u] at h₁
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,norm_add_sq_real,
    real_inner_smul_left,real_inner_smul_right,real_inner_comm v u] at h₂
  rw [inner_sub_left]
  apply mul_left_cancel₀ hsum.ne'
  linear_combination 2*b*a*h₁+(b-a)*h₂

/-- Arithmetic mean of the two scaling factors. The coefficient of the
test vector before multiplication by twice the step is a*b*mean. -/
noncomputable def mean (p a b : ℝ) := (a^(p-2)+b^(p-2))/2

/-- Half difference of the powers. For p below two it produces two
positive endpoint contributions. -/
noncomputable def gap (p a b : ℝ) := (a^(p-2)-b^(p-2))/2

/-- The weighted identity in any real Hilbert inner product. -/
theorem power_identity {a b : ℝ} (ha : 0 < a) (hb : a ≤ b)
    (p : ℝ) (u v W : H) (hw : (b+a) • W=b • u+a • v) :
    2*(a*b*mean p a b)*⟪u-v,W⟫ =
      b^p*‖u‖^2-a^p*‖v‖^2+gap p a b*(b^2*‖u‖^2+a^2*‖v‖^2)-
        (b^2-a^2)*mean p a b*‖W‖^2 := by
  have ha' : a^p=a^(p-2)*a^2 := by
    rw [← Real.rpow_two,← Real.rpow_add ha,sub_add_cancel]
  have hb' : b^p=b^(p-2)*b^2 := by
    rw [← Real.rpow_two,← Real.rpow_add (ha.trans_le hb),sub_add_cancel]
  rw [ha',hb',gap]
  have h := gradient_identity ha hb u v W hw
  unfold mean
  linear_combination ((a^(p-2)+b^(p-2))/2)*h

/-- At power one, the test factor is the midpoint and the stage
square is absorbed by the inverse test in the velocity estimate. -/
theorem first_power {a b : ℝ} (ha : 0 < a) (hb : a ≤ b) (u v W : H)
    (hw : (b+a) • W=b • u+a • v) :
    (a+b)*⟪u-v,W⟫=b*‖u‖^2-a*‖v‖^2+
      (b-a)/2*((b/a)*‖u‖^2+(a/b)*‖v‖^2)-(b-a)*((b+a)^2/(2*b*a))*‖W‖^2 := by
  have ht := ha.trans_le hb
  have h := power_identity ha hb 1 u v W hw
  rw [mean,gap,show (1:ℝ)-2= -1 by norm_num,Real.rpow_neg_one,Real.rpow_neg_one,
    Real.rpow_one,Real.rpow_one] at h
  apply mul_left_cancel₀ (show 2*a*b ≠ 0 by positivity)
  field_simp at h ⊢
  linear_combination h

/-- The mean is comparable to the right-node power under the
node comparison. Equal arguments include the steps after prediction. -/
theorem mean_estimate {s t p q₀ : ℝ} (hs : 0 < s) (ht : s ≤ t)
    (hq : 0 < q₀) (hr : q₀ ≤ s/t) (hp : 1 ≤ p) (hp₂ : p ≤ 2) :
    q₀*t^p ≤ s*t*mean p s t ∧ s*t*mean p s t ≤ t^p ∧
    (t^2-s^2)*mean p s t ≤ (2/q₀)*(t-s)*t^(p-1) := by
  have h := hs.trans_le ht
  have hq₁ := (le_div_iff₀ h).mp hr
  have hd : t^(p-2) ≤ s^(p-2) :=
    Real.rpow_le_rpow_of_nonpos hs ht (sub_nonpos.mpr hp₂)
  have hl : s*t*t^(p-2) ≤ s*t*mean p s t :=
    mul_le_mul_of_nonneg_left (by unfold mean; linarith) (by positivity)
  have hu : s*t*mean p s t ≤ s*t*s^(p-2) :=
    mul_le_mul_of_nonneg_left (by unfold mean; linarith) (by positivity)
  have he (x : ℝ) (hx : 0 < x) : x*x^(p-2)=x^(p-1) := by
    nth_rw 1 [← Real.rpow_one x]
    rw [← Real.rpow_add hx,show 1+(p-2)=p-1 by ring]
  have hw : t*t^(p-1)=t^p := by rw [Real.rpow_sub_one h.ne',mul_div_cancel₀ _ h.ne']
  have upper : s*t*s^(p-2) ≤ t^p := by
    rw [mul_comm s t,mul_assoc,he s hs]
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs.le ht (sub_nonneg.mpr hp)) h.le).trans_eq hw
  refine ⟨le_trans ?_ hl,hu.trans upper,?_⟩
  · rw [mul_assoc,he t h,← hw,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hq₁ (by positivity)
  · have hsmall : q₀*t*mean p s t ≤ t^(p-1) := by
      apply le_of_mul_le_mul_left _ h
      have hm : 0 ≤ mean p s t := by unfold mean; positivity
      have hu' := mul_le_mul_of_nonneg_right hq₁ (mul_nonneg h.le hm)
      linarith only [hu',hu,upper,hw]
    apply le_of_mul_le_mul_left _ hq
    have h₁ := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ 2*(t-s) by linarith)
    have h₂ : 0 ≤ q₀*mean p s t*(t-s)^2 := by unfold mean; positivity
    have hid : q₀*(2/q₀)=2 := mul_div_cancel₀ _ hq.ne'
    conv_rhs => rw [← mul_assoc,← mul_assoc,hid]
    linarith only [h₁,h₂]

/-- The difference of the two powers controls the smaller endpoint
coefficient with the margin q₀²/4. -/
theorem gap_estimate {s t p q₀ : ℝ} (hs : 0 < s) (ht : s ≤ t)
    (hq : 0 < q₀) (hr : q₀ ≤ s/t) (hp : 1 ≤ p) (hp₁ : p ≤ 3/2) :
    q₀^2/4*(t-s)*t^(p-1) ≤ gap p s t*s^2 := by
  have h := hs.trans_le ht
  let q := s/t
  have hq₀ : 0 < q := div_pos hs h
  have hq₁ : q ≤ 1 := (div_le_one h).mpr ht
  have h₁ := rpow_one_add_le_one_add_mul_self (show -1 ≤ q-1 by linarith)
    (show 0 ≤ 2-p by linarith) (show 2-p ≤ 1 by linarith)
  rw [show 1+(q-1)=q by ring] at h₁
  have h₂ : (1-q)/2 ≤ 1-q^(2-p) := by
    linarith only [h₁,mul_nonneg (sub_nonneg.mpr hp₁) (sub_nonneg.mpr hq₁)]
  have h₃ : q₀^2 ≤ q^p := by
    apply (pow_le_pow_left₀ hq.le hr 2).trans
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hq₀ hq₁ (by linarith)
  have h₄ := mul_le_mul h₃ h₂ (div_nonneg (sub_nonneg.mpr hq₁) (by norm_num)) (by positivity)
  rw [mul_sub (q^p),← Real.rpow_add hq₀,show p+(2-p)=2 by ring,Real.rpow_two] at h₄
  have heq : gap p s t*s^2=(q^p-q^2)*t^p/2 := by
    unfold gap q
    rw [Real.div_rpow hs.le h.le,Real.rpow_sub hs,Real.rpow_sub h,Real.rpow_two,Real.rpow_two]
    field_simp
  have heq' : (t-s)*t^(p-1)=(1-q)*t^p := by
    unfold q
    rw [Real.rpow_sub_one h.ne']
    field_simp
  rw [heq,mul_assoc,heq']
  linarith only [mul_le_mul_of_nonneg_right h₄ (Real.rpow_nonneg h.le p)]

end CNSAV.Weights
