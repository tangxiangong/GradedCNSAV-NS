import CNSAV.WeightedIdentity
import Mathlib.Tactic.Abel

/-! Two tests for the weighted Stokes step. The time-power identity
produces both nodal high norms directly. No estimate of a high jump by
a past solution or restriction of p by the node ratio is needed. -/
namespace CNSAV.DirectEnergy
open scoped RealInnerProductSpace
open Weights

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Stage on a regular step of the predicted interval. -/
noncomputable def weightedStage (s t : ℝ) (x y : V) :=
  CNSAV.stage (t/(t+s)) x y

/-- Numerical dissipation coefficient of the mass test. -/
noncomputable def jumpWeight (s t : ℝ) := (t-s)/(t+s)

/-- Test in the order-p inner product. The weight grows before the switch
and is constant afterwards. The positive step k is the actual elapsed time. -/
theorem clipped_balance (A : V →ₗ[ℝ] V) (L : V →ₗ[ℝ] H) (x y W f : V)
    {s t k : ℝ} (hs : 0 < s) (hst : s ≤ t) (p : ℝ)
    (hw : (t+s) • W=t • x+s • y)
    (equation : x-y+k • A W=k • f) :
    let a := s*t*mean p s t
    t^p*‖L x‖^2-s^p*‖L y‖^2+gap p s t*(t^2*‖L x‖^2+s^2*‖L y‖^2)
      +2*k*a*⟪L (A W),L W⟫ =
      (t^2-s^2)*mean p s t*‖L W‖^2+2*k*a*⟪L f,L W⟫ := by
  have h := congrArg (fun v : V => ⟪L v,L W⟫) equation
  simp only [map_add,map_sub,map_smul,inner_add_left,real_inner_smul_left] at h
  have hw' := congrArg (fun v => L v) hw
  simp only [map_add,map_smul] at hw'
  dsimp only
  linear_combination (2*(s*t*mean p s t))*h-power_identity hs hst p (L x) (L y) (L W) hw'

/-- High-order estimate for any clipped increment between zero and k.
The prescribed interpolation and load bounds are local spatial inequalities.
Only the gradient of the stage and the high load norm enter the right side. -/
theorem clipped_forced (A : V →ₗ[ℝ] V) (L : V →ₗ[ℝ] H) (x y W f : V)
    {s t k p q b Fₚ : ℝ} (hs : 0 < s) (hst : s ≤ t) (hstep : t-s ≤ k)
    (hq : 0 < q) (hr : q ≤ s/t) (hp : 1 ≤ p) (hp₁ : p ≤ 3/2)
    (hw : (t+s) • W=t • x+s • y)
    (equation : x-y+k • A W=k • f) :
    let D₀ := ⟪A W,W⟫
    let Dₚ := ⟪L (A W),L W⟫
    0 ≤ Dₚ →
    ((2/q)*t^(p-1)*‖L W‖^2 ≤ (q/2)*t^p*Dₚ+b*D₀) →
    (|⟪L f,L W⟫| ≤ Fₚ*Real.sqrt Dₚ) →
    t^p*‖L x‖^2-s^p*‖L y‖^2+
      (q^2/4)*(t-s)*t^(p-1)*(‖L x‖^2+‖L y‖^2)+(q/2)*k*t^p*Dₚ ≤
      k*(b*D₀+t^p*Fₚ^2) := by
  intro D₀ Dₚ hDₚ interp fₚ
  let a := s*t*mean p s t
  have ht := hs.trans_le hst
  have hk := (sub_nonneg.mpr hst).trans hstep
  obtain ⟨hmin,hmax,hd⟩ := mean_estimate hs hst hq hr hp (by linarith)
  have ha : 0 ≤ a := (show 0 ≤ q*t^p by positivity).trans hmin
  have hn := gap_estimate hs hst hq hr hp hp₁
  have hgap : 0 ≤ gap p s t := by
    have h : 0 ≤ gap p s t*s^2 :=
      (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hst)) (by positivity)).trans hn
    exact nonneg_of_mul_nonneg_left h (by positivity)
  have hxy : (q^2/4)*(t-s)*t^(p-1)*(‖L x‖^2+‖L y‖^2) ≤
      gap p s t*(t^2*‖L x‖^2+s^2*‖L y‖^2) := by
    have h₁ := mul_le_mul_of_nonneg_right hn (add_nonneg (sq_nonneg ‖L x‖) (sq_nonneg ‖L y‖))
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le hst 2)
      (mul_nonneg hgap (sq_nonneg ‖L x‖))
    linarith only [h₁,h₂]
  have hF : 2*⟪L f,L W⟫ ≤ Dₚ+Fₚ^2 := by
    nlinarith only [(le_abs_self _).trans fₚ,Real.sq_sqrt hDₚ,sq_nonneg (Real.sqrt Dₚ-Fₚ)]
  have hFt : 2*k*a*⟪L f,L W⟫ ≤ k*a*Dₚ+k*t^p*Fₚ^2 := by
    have h := mul_le_mul_of_nonneg_left hF (mul_nonneg hk ha)
    have h' : a ≤ t^p := hmax
    linarith only [h,mul_le_mul_of_nonneg_right h' (mul_nonneg hk (sq_nonneg Fₚ))]
  have hfloor : k*q*t^p*Dₚ ≤ k*a*Dₚ := by
    have h' : q*t^p ≤ a := hmin
    linarith only [mul_le_mul_of_nonneg_right h' (mul_nonneg hk hDₚ)]
  have hstage : (t^2-s^2)*mean p s t*‖L W‖^2 ≤ k*((q/2)*t^p*Dₚ+b*D₀) := by
    have h := mul_le_mul_of_nonneg_right hd (sq_nonneg ‖L W‖)
    have h' := mul_le_mul_of_nonneg_right hstep
      (show 0 ≤ (2/q)*t^(p-1)*‖L W‖^2 by positivity)
    apply le_trans _ (mul_le_mul_of_nonneg_left interp hk)
    linarith only [h,h']
  have hₚ := clipped_balance A L x y W f hs hst p hw equation
  change t^p*‖L x‖^2-s^p*‖L y‖^2+gap p s t*(t^2*‖L x‖^2+s^2*‖L y‖^2)+
    2*k*a*Dₚ=(t^2-s^2)*mean p s t*‖L W‖^2+2*k*a*⟪L f,L W⟫ at hₚ
  linarith only [hₚ,hxy,hstage,hFt,hfloor]

private theorem weighted_stage_eq (x y : V) {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    (t+s) • weightedStage s t x y=t • x+s • y := by
  have hd := (add_pos (hs.trans hst) hs).ne'
  unfold weightedStage stage
  rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ hd,mul_sub,mul_one,
    mul_div_cancel₀ _ hd,add_sub_cancel_left]

/-- Adding the discrete mass test also gives nodal estimates for
a forced Stokes problem without any assumption of SAV cancellation. -/
theorem two_test_forced (A : V →ₗ[ℝ] V) (L : V →ₗ[ℝ] H) (x y f : V)
    {s t p q b F₀ Fₚ : ℝ} (hs : 0 < s) (hst : s < t)
    (hq : 0 < q) (hr : q ≤ s/t) (hp : 1 ≤ p) (hp₁ : p ≤ 3/2)
    (hb : 0 ≤ b)
    (equation : x-y+(t-s) • A (weightedStage s t x y) = (t-s) • f) :
    let W := weightedStage s t x y
    let k := t-s
    let B := 1+b
    let D₀ := ⟪A W,W⟫
    let Dₚ := ⟪L (A W),L W⟫
    0 ≤ D₀ → 0 ≤ Dₚ →
    ((2/q)*t^(p-1)*‖L W‖^2 ≤ (q/2)*t^p*Dₚ+b*D₀) →
    (|⟪f,W⟫| ≤ F₀*Real.sqrt D₀) →
    (|⟪L f,L W⟫| ≤ Fₚ*Real.sqrt Dₚ) →
    B*(‖x‖^2-‖y‖^2)+t^p*‖L x‖^2-s^p*‖L y‖^2+
       B*jumpWeight s t*‖x-y‖^2+
       (q^2/4)*k*t^(p-1)*(‖L x‖^2+‖L y‖^2)+k*D₀+
       (q/2)*k*t^p*Dₚ ≤ k*(B*F₀^2+t^p*Fₚ^2) := by
  intro W k B D₀ Dₚ hD₀ hDₚ interp f₀ fₚ
  have hhi := clipped_forced A L x y W f hs hst.le le_rfl hq hr hp hp₁
    (weighted_stage_eq x y hs hst) equation hDₚ interp fₚ
  have hk : 0 ≤ k := sub_nonneg.mpr hst.le
  have hB : 0 ≤ B := by unfold B; positivity
  have he : 2*⟪x-y,W⟫=‖x‖^2-‖y‖^2+jumpWeight s t*‖x-y‖^2 := by
    have hj : 2*(t/(t+s))-1=jumpWeight s t := by
      have ht := hs.trans hst
      unfold jumpWeight
      field_simp
      ring
    rw [← hj]
    exact polarization _ _ _
  have h := congrArg (fun v : V => ⟪v,W⟫) equation
  simp only [inner_add_left,real_inner_smul_left] at h
  have hF₀ : 2*⟪f,W⟫ ≤ D₀+F₀^2 := by
    nlinarith only [(le_abs_self _).trans f₀,Real.sq_sqrt hD₀,sq_nonneg (Real.sqrt D₀-F₀)]
  have low : ‖x‖^2-‖y‖^2+jumpWeight s t*‖x-y‖^2+k*D₀ ≤ k*F₀^2 := by
    change ⟪x-y,W⟫+k*D₀=k*⟪f,W⟫ at h
    linarith only [h,he,mul_le_mul_of_nonneg_left hF₀ hk]
  have total := mul_le_mul_of_nonneg_left low hB
  change t^p*‖L x‖^2-s^p*‖L y‖^2+
      (q^2/4)*k*t^(p-1)*(‖L x‖^2+‖L y‖^2)+(q/2)*k*t^p*Dₚ ≤
      k*(b*D₀+t^p*Fₚ^2) at hhi
  unfold B at total ⊢
  linarith only [total,hhi]

/-- The nodal gradient differs from the stage gradient by a fraction of
the gradient of the jump. Only a mass jump is needed since both nodal
norms of order p occur in the higher test. -/
theorem nodal_dissipation (L : V →ₗ[ℝ] H) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (G : V →ₗ[ℝ] E) (x y : V) {s t p d : ℝ}
    (hs : 0 < s) (hst : s < t) (hd : 0 ≤ d)
    (interp : t*‖G (x-y)‖^2 ≤ d*(‖x-y‖^2+t^p*‖L (x-y)‖^2)) :
    let k := t-s
    let W := weightedStage s t x y
    k*‖G x‖^2 ≤ 2*k*‖G W‖^2+4*d*jumpWeight s t*‖x-y‖^2+
      4*d*k*t^(p-1)*(‖L x‖^2+‖L y‖^2) := by
  intro k W
  have ht := hs.trans hst
  have hk : 0 ≤ k := sub_nonneg.mpr hst.le
  have hsum := add_pos ht hs
  have hy : x=W+(1-t/(t+s)) • (x-y) := by unfold W weightedStage stage; module
  have coeff : 0 ≤ 1-t/(t+s) ∧ 1-t/(t+s) ≤ 1 :=
    ⟨sub_nonneg.mpr ((div_le_one hsum).mpr (by linarith)),sub_le_self _ (by positivity)⟩
  have hg : ‖G x‖ ≤ ‖G W‖+‖G (x-y)‖ := by
    conv_lhs => rw [hy,map_add,map_smul]
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg coeff.1]
    exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) coeff.2)
  have hg' : ‖G x‖^2 ≤ 2*‖G W‖^2+2*‖G (x-y)‖^2 := by
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hg 2,sq_nonneg (‖G W‖-‖G (x-y)‖)]
  have hL : ‖L (x-y)‖^2 ≤ 2*(‖L x‖^2+‖L y‖^2) := by
    rw [map_sub]
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (L x) (L y)) 2,
      sq_nonneg (‖L x‖-‖L y‖)]
  have hj : k/t ≤ 2*jumpWeight s t := by
    change k/t ≤ 2*(k/(t+s))
    rw [← mul_div_assoc,div_le_div_iff₀ ht hsum]
    linarith only [mul_le_mul_of_nonneg_left hst.le hk]
  have hI : k*‖G (x-y)‖^2 ≤ d*(k/t)*‖x-y‖^2+d*k*t^(p-1)*‖L (x-y)‖^2 := by
    calc
      _ = k/t*(t*‖G (x-y)‖^2) := by field_simp
      _ ≤ k/t*(d*(‖x-y‖^2+t^p*‖L (x-y)‖^2)) :=
        mul_le_mul_of_nonneg_left interp (div_nonneg hk ht.le)
      _ = _ := by rw [Real.rpow_sub_one ht.ne']; ring
  have h₁ := mul_le_mul_of_nonneg_right hj (mul_nonneg hd (sq_nonneg ‖x-y‖))
  have h₂ := mul_le_mul_of_nonneg_left hL (show 0 ≤ d*k*t^(p-1) by positivity)
  linarith only [mul_le_mul_of_nonneg_left hg' hk,hI,h₁,h₂]

/-- The reciprocal of this number is a valid common dissipation factor. -/
noncomputable def nodalConstant (q d : ℝ) := 3+4*d+(4*d+1)/(q^2/4)

/-- The full forced estimate with positive nodal and stage dissipation,
obtained directly from the high and low tests of the vector equation. -/
theorem two_test_nodal_step (A : V →ₗ[ℝ] V) (L : V →ₗ[ℝ] H)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (G : V →ₗ[ℝ] E)
    (x y f : V) {s t p q b d F₀ Fₚ : ℝ} (hs : 0 < s) (hst : s < t)
    (hq : 0 < q) (hr : q ≤ s/t) (hp : 1 ≤ p) (hp₁ : p ≤ 3/2)
    (hb : 0 ≤ b) (hd : 0 ≤ d)
    (equation : x-y+(t-s) • A (weightedStage s t x y) = (t-s) • f) :
    let W := weightedStage s t x y
    let k := t-s
    let B := 1+b
    let D₀ := ⟪A W,W⟫
    let Dₚ := ⟪L (A W),L W⟫
    ‖G W‖^2=D₀ → 0 ≤ Dₚ →
    ((2/q)*t^(p-1)*‖L W‖^2 ≤ (q/2)*t^p*Dₚ+b*D₀) →
    (t*‖G (x-y)‖^2 ≤ d*(‖x-y‖^2+t^p*‖L (x-y)‖^2)) →
    (|⟪f,W⟫| ≤ F₀*Real.sqrt D₀) →
    (|⟪L f,L W⟫| ≤ Fₚ*Real.sqrt Dₚ) →
    B*(‖x‖^2-‖y‖^2)+t^p*‖L x‖^2-s^p*‖L y‖^2+
      (1/nodalConstant q d)*k*(D₀+‖G x‖^2+t^(p-1)*‖L x‖^2) ≤
        k*(B*F₀^2+t^p*Fₚ^2) := by
  intro W k B D₀ Dₚ repr hDₚ interp jumpInterp f₀ fₚ
  have ht := hs.trans hst
  have hk : 0 ≤ k := sub_nonneg.mpr hst.le
  have hj : 0 ≤ jumpWeight s t := div_nonneg hk (add_pos ht hs).le
  have hD₀ : 0 ≤ D₀ := (sq_nonneg _).trans_eq repr
  have hforce := two_test_forced A L x y f hs hst hq hr hp hp₁ hb equation hD₀ hDₚ interp f₀ fₚ
  let J := jumpWeight s t*‖x-y‖^2
  let X := k*t^(p-1)*(‖L x‖^2+‖L y‖^2)
  let Z := k*(D₀+‖G x‖^2+t^(p-1)*‖L x‖^2)
  let K := nodalConstant q d
  have hK : 0 < K := by unfold K nodalConstant; positivity
  have hX : 0 ≤ X := by unfold X; positivity
  have hJ : 0 ≤ J := by unfold J; positivity
  have hp₀ := nodal_dissipation L G x y hs hst hd jumpInterp
  have hnod : Z ≤ 3*(k*D₀)+4*d*J+(4*d+1)*X := by
    change k*‖G x‖^2 ≤ 2*k*‖G W‖^2+4*d*jumpWeight s t*‖x-y‖^2+
      4*d*k*t^(p-1)*(‖L x‖^2+‖L y‖^2) at hp₀
    rw [repr] at hp₀
    unfold Z J X
    linarith only [hp₀,show 0 ≤ k*t^(p-1)*‖L y‖^2 by positivity]
  have hrec : 0 ≤ (4*d+1)/(q^2/4) := by positivity
  have h₁ : 3 ≤ K := by unfold K nodalConstant; linarith
  have h₂ : 4*d ≤ K*B := by
    have h : 4*d ≤ K := by unfold K nodalConstant; linarith
    exact h.trans (le_mul_of_one_le_right hK.le (le_add_of_nonneg_right hb))
  have h₃ : 4*d+1 ≤ K*(q^2/4) := by
    rw [← div_le_iff₀ (by positivity : 0 < q^2/4)]
    unfold K nodalConstant
    linarith
  have hZ : 1/K*Z ≤ k*D₀+B*J+q^2/4*X := by
    rw [one_div,inv_mul_le_iff₀ hK]
    linarith only [hnod,mul_le_mul_of_nonneg_right h₁ (mul_nonneg hk hD₀),
      mul_le_mul_of_nonneg_right h₂ hJ,mul_le_mul_of_nonneg_right h₃ hX]
  have hhi : 0 ≤ q/2*k*t^p*Dₚ := by positivity
  change B*(‖x‖^2-‖y‖^2)+t^p*‖L x‖^2-s^p*‖L y‖^2+B*jumpWeight s t*‖x-y‖^2+
    q^2/4*k*t^(p-1)*(‖L x‖^2+‖L y‖^2)+k*D₀+q/2*k*t^p*Dₚ ≤ k*(B*F₀^2+t^p*Fₚ^2) at hforce
  unfold Z X J K at hZ
  linarith only [hZ,hforce,hhi]

end CNSAV.DirectEnergy
