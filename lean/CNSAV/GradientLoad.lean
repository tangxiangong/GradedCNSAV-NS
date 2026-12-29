import CNSAV.RateData
import CNSAV.MeanConsistency

/-! The L² residual required by the direct gradient test. The spatial
product bounds and the quadrature estimate are kept separate. The
coefficient in front of past gradients is obtained by Young's inequality. -/
namespace CNSAV.Paper
open scoped RealInnerProductSpace BigOperators

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [InnerProductSpace ℝ V] in
private theorem five_terms (a b c d e : V) :
    ‖a-b-c-d-e‖^2 ≤ 8*(‖a‖^2+‖b‖^2+‖c‖^2+‖d‖^2+‖e‖^2) := by
  have two (x y : V) : ‖x-y‖^2 ≤ 2*‖x‖^2+2*‖y‖^2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 2
    nlinarith only [h,sq_nonneg (‖x‖-‖y‖)]
  rw [show a-b-c-d-e=((a-b)-(c- -d))-e by abel]
  have hc := two c (-d)
  rw [norm_neg] at hc
  linarith only [two ((a-b)-(c- -d)) e,two (a-b) (c- -d),two a b,hc,sq_nonneg ‖e‖]

/-- Two-level energy history for the gradient test at step n+1. -/
noncomputable def pastGrad (cut : ℕ) (J : H ≃L[ℝ] V) (t : ℕ → ℝ) (e : ℕ → V) (n : ℕ) :=
  gradEnergy cut J t e n + gradEnergy cut J t e (n-1)

/-- Endpoint mass errors from the two preceding positive nodes. -/
noncomputable def pastMass (e : ℕ → V) (n : ℕ) := ‖e n‖^2+‖e (n-1)‖^2

/-- An explicit coefficient for the summable terms in the gradient test. -/
noncomputable def gradLoadCost (R D χ : ℝ) := 8*(2+2*R+χ^2*R+D*R)+2

/-- Allocate the five residual terms to the previous gradients and the
summable lower-order costs. The exponent μ is 4α−3. -/
theorem grad_load_scalar {t μ R D χ l g m G r f a b c d : ℝ}
    (ht : 0 < t) (hμ : 0 < μ) (hu : μ ≤ 1) (hR : 1 ≤ R) (hD : 0 ≤ D)
    (hg : 0 ≤ g) (hm : 0 ≤ m) (hr : 0 ≤ r)
    (split : f ≤ 8*(a+r+b+c+d))
    (cov : a ≤ R*l^2)
    (principal : b ≤ R*(g+l^2+G))
    (adv : c ≤ D*(R*(m+l^2))+μ/(32*R)*(R*(l^2+G/t)))
    (scalar : d ≤ χ^2*R*l^2) :
    2*g+f ≤ gradLoadCost R D χ*(r+l^2+g+m)+(μ/4/t+8*R)*G := by
  have h₀ : 0 < R := by linarith
  have hχ : 0 ≤ χ^2*R := by positivity
  have h₁ : μ/(32*R)*(R*(l^2+G/t))=μ/32*l^2+μ/32/t*G := by field_simp
  rw [h₁] at adv
  have hs := mul_le_mul_of_nonneg_right hu (sq_nonneg l)
  let E := r+l^2+g+m
  have hE : l^2 ≤ E := by unfold E; linarith
  have h₂ := mul_le_mul_of_nonneg_left hE hχ
  have h₃ := mul_le_mul_of_nonneg_left (show m+l^2 ≤ E by unfold E; linarith) (mul_nonneg hD h₀.le)
  have h₄ := mul_le_mul_of_nonneg_left (show g+2*l^2 ≤ 2*E by unfold E; linarith) h₀.le
  unfold E at h₂ h₃ h₄
  unfold gradLoadCost
  rw [show μ/4/t=8*(μ/32/t) by ring]
  linarith only [split,cov,principal,adv,scalar,hs,h₂,h₃,h₄,hr,hg,hm,sq_nonneg l]

variable [CompleteSpace H] [CompleteSpace V]

/-- Inputs to the additional Stokes test. R bounds the reference derivatives
and the known transported products. D is chosen after R in the
spatial interpolation inequality. Neither controls the error globally. -/
structure GradientInputs (J : H ≃L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] V)
    {N t τ α} (g : Grid N t τ α) (cut : ℕ) (U ref M F : ℕ → V) where
  /-- Uniform regularity constant for the individual solutions. -/
  R : ℝ
  /-- Constant multiplying the lower mass norm in the transport test. -/
  D : ℝ
  /-- Positive Stokes image of the semidiscrete reference velocity. -/
  curve : ℝ → V
  /-- First time derivative of the Stokes image. -/
  first : ℝ → V
  /-- Second time derivative of the Stokes image. -/
  second : ℝ → V
  /-- R can be enlarged once to be at least one. -/
  one : 1 ≤ R
  /-- Nonnegative Young coefficient. -/
  positive : 0 ≤ D
  /-- Point values of the continuous-in-time Stokes image. -/
  samples : ∀ i, 1 ≤ i → i ≤ N+2 → curve (t i)=stokesOperator J (ref i)
  /-- The same reference mean is used in the equation and quadrature. -/
  means : ∀ j < N, (∫ x in (t (j+2))..(t (j+3)), curve x) =
    k t (j+3) • stokesOperator J (M (j+2))
  /-- The semidiscrete smoothing estimates on the regular intervals.
  Adjacent-node comparability is included in the uniform constant R. -/
  smooth : ∀ j < N, ∀ x ∈ Set.Icc (t (j+2)) (t (j+3)),
    HasDerivAt curve (first x) x ∧ HasDerivAt first (second x) x ∧
    ‖first x‖ ≤ R/(t (j+3))^2 ∧ ‖second x‖ ≤ R/(t (j+3))^3

  /-- The two fluctuations in the convection have zero mixed means. -/
  covariance : ∀ j < N, (t (j+3))^2*‖F (j+2)-B (M (j+2)) (M (j+2))‖^2 ≤
    R*residualSize t j^2
  /-- Consistency and stability of extrapolation in the mass norm. -/
  massHistory : ∀ j < N, ‖history t U (j+2)-M (j+2)‖^2 ≤
    R*(pastMass (err U ref) (j+2)+residualSize t j^2)
  /-- Consistency and stability of extrapolation in the gradient norm. -/
  gradHistory : ∀ j < N, t (j+3)*‖J.symm (history t U (j+2)-M (j+2))‖^2 ≤
    R*(residualSize t j^2+pastGrad cut J t (err U ref) (j+2)/t (j+3))
  /-- Hölder, the Raviart–Thomas interpolation inequality, and Young
  applied with a freely chosen first-argument velocity. -/
  advect : ∀ j < N, ∀ v, (t (j+3))^2*‖B v (M (j+2))‖^2 ≤
    D*‖v‖^2+(4*α-3)/(32*R)*(t (j+3)*‖J.symm v‖^2)
  /-- The coefficient of the transported velocity in the initial interval
  uses only the known extrapolation. The second estimate is for any Stokes response. -/
  predicted : ∀ j < N, j+2 < cut →
    let i := j+3
    let Y := history t U (j+2)
    let c := velocityWeight cut t (j+2)*k t i
    (t i)^2*‖B Y (stageValue cut t U i-M (j+2))‖^2 ≤
      R*(t i*‖J.symm (stageValue cut t (err U ref) i)‖^2+residualSize t j^2) ∧
    ∀ a, stokesShift J 1 c a=U (j+2) → (t i)^2*‖B Y a‖^2 ≤ R
  /-- On the positive-time tail the transported velocity is extrapolated. -/
  extrapolated : ∀ j < N, cut ≤ j+2 →
    let i := j+3
    let Y := history t U (j+2)
    (t i)^2*‖B Y (Y-M (j+2))‖^2 ≤
      R*(residualSize t j^2+pastGrad cut J t (err U ref) (j+2)) ∧
    (t i)^2*‖B Y Y‖^2 ≤ R

variable {N cut j : ℕ} {t : ℕ → ℝ} {τ α γ : ℝ} {u₀ : V}
    {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {U P ref M F : ℕ → V}
    {S : ℕ → ℝ} {g : Grid N t τ α}

/-- The nonnegative costs already estimated in the lower energy, plus
the two consistency remainders. Index j corresponds to the right node j+3. -/
noncomputable def gradSource (J : H ≃L[ℝ] V) (cut : ℕ) (t : ℕ → ℝ)
    (U ref M : ℕ → V) (j : ℕ) :=
  let n := j+2
  let e := err U ref
  k t (n+1)*(diffusionCost J cut t ref M n+(residualSize t j)^2+
    t (n+1)*‖J.symm (stageValue cut t e (n+1))‖^2+pastMass e n)

/-- Squaring the actual residual requires only the normalized SAV
deviation, the earlier gradients and the source terms above. -/
theorem gradient_step [FiniteDimensional ℝ V]
    (sol : WeightedTrajectory (N+2) cut t 1 γ u₀ J B U P S)
    (bounds : GradientInputs J B g cut U ref M F)
    {l : ℕ} (hi : l < N) (sem : Integrated J t ref M F (l+2))
    {L : ℝ} (hχ : |SAV.deviation γ t S (l+2)| ≤ L*residualSize t l) :
    let G := gradEnergy cut J t (err U ref)
    let n := l+2
    G (n+1)-G n ≤ gradLoadCost bounds.R bounds.D L*gradSource J cut t U ref M l+
      (t (n+1)-t n)*((4*α-3)/4/t (n+1)+8*bounds.R)*(G n+G (l+1)) := by
  let n := l+2
  let i := n+1
  let s := t i
  let Y := history t U n
  let v := M n
  let e := err U ref
  let W := stageValue cut t e i
  let R := bounds.R
  let χ := SAV.deviation γ t S n
  let G := pastGrad cut J t e n
  let d := residualSize t l
  let f := massResidual J B cut γ t S U P ref M F n
  let z := stokesOperator J (stageValue cut t ref i-v)
  let a := F n-B v v
  let r := s^2*‖z‖^2
  let g₁ := s*‖J.symm W‖^2
  have hn : n < N+2 := by unfold n; omega
  have hs : 0 < s := (sol.time_nonneg hn.le).trans_lt (sol.inc n hn)
  have hg₁ : 0 ≤ g₁ := mul_nonneg hs.le (sq_nonneg _)
  have hG : 0 ≤ G := by unfold G pastGrad gradEnergy; positivity
  have hR := bounds.one
  have hR' : 0 < R := by unfold R; linarith
  have hμ : 0 < 4*α-3 := by linarith [g.alphaLower]
  have hh : ∃ w b, (1+χ) • convectionLoad B t U P n=B Y w+χ • B Y b ∧
      s^2*‖B Y (w-v)‖^2 ≤ R*(g₁+d^2+G) ∧ s^2*‖B Y b‖^2 ≤ R := by
    by_cases hp : n < cut
    · obtain ⟨b,hb,hu⟩ := predicted_load sol hp
      obtain ⟨hw,ha⟩ := bounds.predicted l hi hp
      refine ⟨stageValue cut t U i,b,hu,?_,ha b hb⟩
      exact hw.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hG) hR'.le)
    · obtain ⟨hw,ha⟩ := bounds.extrapolated l hi (le_of_not_gt hp)
      refine ⟨Y,Y,?_,?_,ha⟩
      · rw [convectionLoad,sol.extrapolate n (le_of_not_gt hp) hn,add_smul,one_smul]
      · exact hw.trans (mul_le_mul_of_nonneg_left (by
          change d^2+G ≤ g₁+d^2+G
          linarith only [hg₁]) hR'.le)
  obtain ⟨w,b,h₀,hw,hb⟩ := hh
  have hsplit : f=a-z-B Y (w-v)-B (Y-v) v-χ • B Y b := by
    change F n-z-(1+χ) • convectionLoad B t U P n=_
    rw [h₀]
    unfold a
    simp only [map_sub,ContinuousLinearMap.sub_apply]
    abel
  have hf : s^2*‖f‖^2 ≤ 8*(s^2*‖a‖^2+r+s^2*‖B Y (w-v)‖^2+
      s^2*‖B (Y-v) v‖^2+s^2*‖χ • B Y b‖^2) := by
    rw [hsplit]
    exact (mul_le_mul_of_nonneg_left (five_terms _ _ _ _ _) (sq_nonneg s)).trans_eq
      (by unfold r; ring)
  have hsav : s^2*‖χ • B Y b‖^2 ≤ L^2*R*d^2 := by
    have hx : |χ| ≤ L*d := hχ
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [norm_smul,Real.norm_eq_abs,mul_pow]
    have h := mul_le_mul hb hsq (sq_nonneg _) hR'.le
    linarith only [h]
  have hadv := (bounds.advect l hi (Y-v)).trans (add_le_add
    (mul_le_mul_of_nonneg_left (bounds.massHistory l hi) bounds.positive)
    (mul_le_mul_of_nonneg_left (bounds.gradHistory l hi) (by
      have hR₀ : 0 < bounds.R := hR'
      positivity)))
  have hload := grad_load_scalar hs hμ (by linarith [g.alphaUpper]) hR bounds.positive hg₁
    (show 0 ≤ pastMass e n by unfold pastMass; positivity)
    (show 0 ≤ r by unfold r; positivity) hf (bounds.covariance l hi) hw hadv hsav
  have ht := gradient_test_step sol (by unfold n; omega : 2 ≤ n) hn sem
  have hk := sub_nonneg.mpr (sol.inc n hn).le
  let k' := t (n+1)-t n
  have h := mul_le_mul_of_nonneg_left hload hk
  change gradEnergy cut J t e i-gradEnergy cut J t e n ≤
    2*(k'*s*‖J.symm W‖^2)+k'*s^2*‖f‖^2 at ht
  change gradEnergy cut J t e i-gradEnergy cut J t e n ≤
    gradLoadCost R bounds.D L*(k'*(r+d^2+g₁+pastMass e n))+
      k'*((4*α-3)/4/s+8*R)*G
  change k'*(2*g₁+s^2*‖f‖^2) ≤ k'*(gradLoadCost R bounds.D L*(r+d^2+g₁+pastMass e n)+
    ((4*α-3)/4/s+8*R)*G) at h
  unfold g₁ at h ⊢
  linarith only [ht,h]

end CNSAV.Paper
