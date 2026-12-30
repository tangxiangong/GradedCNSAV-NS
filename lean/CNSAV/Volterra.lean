import CNSAV.Kernel

/-! Exponential damping for arbitrary fixed terminal time. The split is
at a positive time b, uniform over all spatial meshes. Damping is applied
only after the initial coefficient has become small. -/

namespace CNSAV.Spatial
open MeasureTheory Set Filter
open scoped RealInnerProductSpace

variable {η ε t s b T h K C R Λ δ M A B : ℝ}

/-- A positive uniform threshold for the small part of the coefficient. -/
noncomputable def smallLevel (η K : ℝ) :=
  1/(4*K*ProbabilityTheory.beta η η)

/-- Cost of the bounded part of the coefficient after the split. -/
noncomputable def largeCost (η K b T : ℝ) :=
  K^2*b^(η-1)*T^(1-2*η)*Real.Gamma η

/-- Damping parameter chosen after the common split time. -/
noncomputable def damping (η K b T : ℝ) := (4*largeCost η K b T)^(1/η)

/-- Scalar coefficient after removing the exponential damping. -/
noncomputable def spaceCost (η K b T : ℝ) :=
  Real.exp (damping η K b T*T)*(2*K*(1+ProbabilityTheory.beta η η))

/-- One exponential and one short-time factor each use a quarter
of the weighted supremum. -/
theorem choices (he : 0 < η) (hK : 0 < K) (hb : 0 < b) (ht : 0 < T) :
    0 < smallLevel η K ∧ 0 < damping η K b T ∧
    K*smallLevel η K*ProbabilityTheory.beta η η=1/4 ∧
    largeCost η K b T*(1/damping η K b T)^η=1/4 := by
  have hx := ProbabilityTheory.beta_pos he he
  have hy : 0 < largeCost η K b T := by unfold largeCost; positivity
  refine ⟨by unfold smallLevel; positivity,by unfold damping; positivity,?_,?_⟩
  · unfold smallLevel
    field_simp
  · rw [damping,one_div,Real.inv_rpow (by positivity),← Real.rpow_mul (by positivity),
      one_div_mul_cancel he.ne',Real.rpow_one]
    field_simp

/-- The power multiplying the supremum is strictly positive at all
interior times, and it cancels the source weight. -/
theorem cancel_weight (ht : 0 < t) (η : ℝ) :
    t^(1-2*η)*t^(2*η-1)=1 := by
  rw [← Real.rpow_add ht,show 1-2*η+(2*η-1)=0 by ring,Real.rpow_zero]

/-- Weakly singular convolution with the error and its actual
time-dependent coefficient. -/
noncomputable def feedback (η t s x y : ℝ) := (t-s)^(η-1)*s^(-η)*x*y

/-- The single majorant used in the integration. Both kernels have
integrable endpoints, even at the rough initial value. -/
noncomputable def envelope (η K b T H M t s : ℝ) :=
  (K*H+K*smallLevel η K*M)*betaKernel η t s+
    K^2*b^(η-1)*M*dampedKernel η (damping η K b T) t s

private theorem damped_power {x : ℝ} (hs : 0 < s)
    (h : Real.exp (-(Λ*s))*s^(1-2*η)*x ≤ M) :
    Real.exp (-(Λ*s))*s^(-η)*x ≤ M*s^(η-1) := by
  have hx := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hs.le (η-1))
  rw [show Real.exp (-(Λ*s))*s^(1-2*η)*x*s^(η-1) =
      Real.exp (-(Λ*s))*(s^(1-2*η)*s^(η-1))*x by ring,
    ← Real.rpow_add hs,show 1-2*η+(η-1)= -η by ring] at hx
  exact hx

/-- Split the feedback at the common time b. The supremum enters only
through the earlier time s in the open interval. -/
theorem feedback_bound {x y : ℝ} (he : 0 < η) (he' : 2*η < 1)
    (hK : 0 < K) (hb : 0 < b) (hM : 0 ≤ M) (hs : 0 < s) (ht : s < t) (hT : t ≤ T)
    (hx : 0 ≤ x) (uniform : x ≤ K) (early : s ≤ b → x ≤ smallLevel η K)
    (sup : Real.exp (-(damping η K b T*s))*s^(1-2*η)*y ≤ M) :
    Real.exp (-(damping η K b T*t))*(K*feedback η t s x y) ≤
      K*smallLevel η K*M*betaKernel η t s+
      K^2*b^(η-1)*M*dampedKernel η (damping η K b T) t s := by
  let L := damping η K b T
  obtain ⟨hδ,hL,_⟩ := choices he hK hb ((hs.trans ht).trans_le hT)
  have hr := sub_pos.mpr ht
  have hmul : Real.exp (-(L*t)) = Real.exp (-(L*(t-s)))*Real.exp (-(L*s)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h₁ := damped_power hs sup
  have h₂ := mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ Real.exp (-(L*(t-s)))*K*(t-s)^(η-1)*x by positivity)
  change Real.exp (-(L*t))*(K*feedback η t s x y) ≤ _
  rw [hmul,feedback]
  apply le_trans (le_of_eq (by unfold L; ring)) (h₂.trans _)
  rcases le_total s b with h|h
  · have ha : Real.exp (-(L*(t-s))) ≤ 1 := Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg hL.le hr.le))
    have hw := mul_le_mul ha (early h) hx zero_le_one
    have he₁ := mul_le_mul_of_nonneg_right hw
      (show 0 ≤ K*M*(s^(η-1)*(t-s)^(η-1)) by positivity)
    apply le_trans _ (le_add_of_nonneg_right (by unfold dampedKernel; positivity))
    unfold betaKernel L at *
    linarith only [he₁]
  · have ha := Real.rpow_le_rpow_of_nonpos hb h (by linarith : η-1 ≤ 0)
    have hw := mul_le_mul uniform ha (Real.rpow_nonneg hs.le _) hK.le
    have he₁ := mul_le_mul_of_nonneg_right hw
      (show 0 ≤ K*M*Real.exp (-(L*(t-s)))*(t-s)^(η-1) by positivity)
    apply le_trans _ (le_add_of_nonneg_left (by unfold betaKernel; positivity))
    unfold dampedKernel L at *
    linarith only [he₁]

/-- A derivative bound on the Duhamel pairing yields a damped,
integrable majorant with a consistency part and a feedback part. -/
theorem envelope_bound {x y H d : ℝ} (he : 0 < η) (he' : 2*η < 1)
    (hK : 0 < K) (hb : 0 < b) (hM : 0 ≤ M) (hH : 0 ≤ H)
    (hs : 0 < s) (ht : s < t) (hT : t ≤ T) (hx : 0 ≤ x)
    (uniform : x ≤ K) (early : s ≤ b → x ≤ smallLevel η K)
    (sup : Real.exp (-(damping η K b T*s))*s^(1-2*η)*y ≤ M)
    (hd : |d| ≤ K*H*betaKernel η t s+K*feedback η t s x y) :
    |Real.exp (-(damping η K b T*t))*d| ≤ envelope η K b T H M t s := by
  have hr := sub_pos.mpr ht
  have hL := (choices he hK hb ((hs.trans ht).trans_le hT)).2.1
  have hq := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hL.le (hs.trans ht).le))
  have h₁ := mul_le_mul_of_nonneg_right hq
    (show 0 ≤ K*H*betaKernel η t s by unfold betaKernel; positivity)
  have h₂ := feedback_bound he he' hK hb hM hs ht hT hx uniform early sup
  rw [abs_mul,abs_of_pos (Real.exp_pos _)]
  apply (mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le).trans
  unfold envelope
  linarith only [h₁,h₂]

end CNSAV.Spatial
