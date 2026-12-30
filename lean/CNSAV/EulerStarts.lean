import CNSAV.Comparison

/-! Both backward Euler starts with the actual Oseen predictor. The
rough part of the advecting velocity is small only in mass. The smooth
part is estimated against the predictor's own energy. -/

namespace CNSAV.Paper
open scoped RealInnerProductSpace BigOperators
open DiscreteInitial

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {N n i j cut : ℕ} {t : ℕ → ℝ} {τ α K R C p γ a b ρ δ ε : ℝ}
    {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {Z : Seminorm ℝ V}
    {L D : V →ₗ[ℝ] V} {u₀ z : V} {u : ℝ → V} {U P : ℕ → V} {S : ℕ → ℝ}

/-- The shifted solve maps mass to order p after multiplication by
the square root of the order-p time weight. -/
theorem PowerScale.shift_high (sp : PowerScale J L D p K) {s : ℝ} {x y : V}
    (hs : 0 < s) (he : stokesShift J 1 s y=x) :
    Real.sqrt (s^p)*‖L y‖ ≤ K*‖x‖ := by
  have hk := sp.one
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_pow]
  exact (sp.scaled hs (shift_estimates hs he).1).trans
    (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _))

variable [FiniteDimensional ℝ V]

/-- An Euler endpoint is the predicted velocity plus the scalar
deviation times its difference from the unforced Stokes response. -/
theorem start_equations (sol : WeightedTrajectory (N+2) cut t 1 γ u₀ J B U P S)
    (hn : n < 2) :
    let s := t (n+1)-t n
    stokesShift J 1 s (P n)+s • B (U n) (P n)=U n ∧
    ∃ v : V, stokesShift J 1 s v=U n ∧
      U (n+1)=P n+SAV.deviation γ t S n • (P n-v) := by
  have hc := hn.trans_le sol.starts
  have hi := hc.trans_le sol.last
  have hw : velocityWeight cut t n=1 := by simp [velocityWeight,hc,weightedTheta,hn]
  have hy : history t U n=U n := by simp [history,hn]
  let s := t (n+1)-t n
  have hs : 0 < s := sub_pos.mpr (sol.inc n hi)
  have hp := sol.oseen n hc
  simp only [hw,one_mul,convectionLoad,hy] at hp
  obtain ⟨inj,surj⟩ := stokesShift_bijective J hs.le zero_le_one
  obtain ⟨v,hv⟩ := surj (U n)
  refine ⟨hp,v,hv,inj ?_⟩
  have hϑ : 0 < savWeight n := by simp [savWeight,hn]
  have hm := ((step_iff_stage (show 0 < velocityWeight cut t n by rw [hw]; norm_num)
    hϑ).mp (sol.advance n hi)).1
  simp only [hw,one_mul,stage,one_smul,sub_self,zero_smul,add_zero,convectionLoad,hy] at hm
  change stokesShift J 1 s (U (n+1))+
    (s*beta γ t n*scalarStage (savWeight n) (S (n+1)) (S n)) • B (U n) (P n)=U n at hm
  change stokesShift J 1 s (U (n+1))=stokesShift J 1 s _
  rw [map_add,map_smul,map_sub,hv,eq_sub_of_add_eq hp,eq_sub_of_add_eq hm,SAV.deviation]
  module

/-- Constant for the two starting fractional norms before conversion
from the individual step length to the right node. -/
noncomputable def eulerCost (K R : ℝ) :=
  let A := 2*K+1
  let P := 2*(A+K*(R+1))
  P+savLimit R*(P+A)

/-- Splitting the shifted convection into rough and smooth parts
gives a bound uniform in the finite element dimension. -/
theorem Fractional.euler_split (sp : Fractional J B Z L D p K)
    {s : ℝ} {x y v : V} (hs : 0 < s) (hs₁ : s ≤ 1)
    (hp : stokesShift J 1 s y+s • B x y=x) (hg : ⟪B x y,y⟫=0)
    (hv : stokesShift J 1 s v=x) (hx : ‖x‖ ≤ R+1)
    (hz : SmoothTest J B Z L u₀ z ρ C)
    (hm : ‖x-z‖ ≤ 2*ρ) (ht : Real.sqrt s*C ≤ ρ) (hr : K*(2*ρ) ≤ 1/2) :
    Real.sqrt (s^p)*‖L v‖ ≤ (2*K+1)*ρ ∧
    Real.sqrt (s^p)*‖L y‖ ≤ 2*(2*K+1+K*(R+1))*ρ := by
  have hk := zero_le_one.trans sp.one
  have hC := (norm_nonneg _).trans hz.high
  have hR := (norm_nonneg _).trans hx
  have surj := (stokesShift_bijective J hs.le zero_le_one).2
  obtain ⟨w,hw⟩ := surj z
  have hv' : stokesShift J 1 s (v-w)=x-z := by rw [map_sub,hv,hw]
  have h₁ := (sp.toPowerScale.shift_high hs hv').trans (mul_le_mul_of_nonneg_left hm hk)
  have hw' := (sp.toPowerScale.contract hs.le hw).trans hz.high
  have he : s^p ≤ s := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hs hs₁ sp.lower.le
  have h₂ := (mul_le_mul (Real.sqrt_le_sqrt he) hw' (norm_nonneg _) (by positivity)).trans ht
  have h₃ := mul_le_mul_of_nonneg_left (norm_sub_le (L v-L w) (-L w)) (Real.sqrt_nonneg (s^p))
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg,← map_sub] at h₃
  have ha : Real.sqrt (s^p)*‖L v‖ ≤ (2*K+1)*ρ := by linarith only [h₁,h₂,h₃]
  refine ⟨ha,?_⟩
  obtain ⟨d,hd⟩ := surj (s • B z y)
  have hd' : stokesShift J 1 s (v-y-d)=s • B (x-z) y := by
    rw [map_sub,map_sub,hv,eq_sub_of_add_eq hp,hd,map_sub,ContinuousLinearMap.sub_apply]
    module
  have h₄ := (sp.resolvent _ _ _ _ hs hd').trans
    (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hm hk).trans hr) (norm_nonneg _))
  have h₅ : Real.sqrt s*‖J.symm y‖ ≤ R+1 := by
    apply le_trans _ hx
    apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
    rw [mul_pow,Real.sq_sqrt hs.le]
    linarith only [prediction_energy hp hg,sq_nonneg ‖y‖,mul_nonneg hs.le (sq_nonneg ‖J.symm y‖)]
  have h₆ : ‖s • B z y‖ ≤ ρ*(R+1) := by
    rw [norm_smul,Real.norm_of_nonneg hs.le]
    apply (mul_le_mul_of_nonneg_left ((sp.mass z y).trans
      (mul_le_mul_of_nonneg_right hz.strong (norm_nonneg _))) hs.le).trans
    simpa only [mul_mul_mul_comm (Real.sqrt s) C,Real.mul_self_sqrt hs.le] using
      mul_le_mul ht h₅ (by positivity) ((by positivity : 0 ≤ Real.sqrt s*C).trans ht)
  have h₇ := (sp.toPowerScale.shift_high hs hd).trans (mul_le_mul_of_nonneg_left h₆ hk)
  have h₈ : ‖L y‖ ≤ ‖L v‖+‖L (v-y-d)‖+‖L d‖ := by
    have h := (norm_sub_le (L v-L (v-y-d)) (L d)).trans
      (add_le_add (norm_sub_le _ _) le_rfl)
    rw [map_sub,map_sub,show L v-(L v-L y-L d)-L d=L y by abel] at h
    simpa only [map_sub] using h
  linarith only [ha,h₇,mul_le_mul_of_nonneg_left h₄ (Real.sqrt_nonneg (s^p)),
    mul_le_mul_of_nonneg_left h₈ (Real.sqrt_nonneg (s^p))]

variable (sol : WeightedTrajectory (N+2) cut t 1 γ u₀ J B U P S)
    (init : ‖u₀‖^2 ≤ R) (hγ : 0 ≤ γ) (hT : γ*t (N+2) ≤ 1) (g : Grid N t τ α)
    (sp : Fractional J B Z L D p K)
include sol init hγ hT sp

/-- Smallness of each actual starting energy follows from the
comparison and two explicit smallness conditions on the interval. -/
theorem euler_start (hz : SmoothTest J B Z L u₀ z ρ C) (hn : n < 2)
    (hr : K*(2*ρ) ≤ 1/2) (ht : t (n+1) ≤ 1) (ht' : Real.sqrt (t (n+1))*C ≤ ρ)
    (hm : ‖U n-z‖ ≤ 2*ρ) :
    highEnergy L p cut t U (n+1) ≤ (1+g.grade^2)^p*(eulerCost K R*ρ)^2 := by
  obtain ⟨hp,v,hv,he⟩ := start_equations sol hn
  have hi : n < N+2 := by omega
  have hR := (sq_nonneg _).trans init
  have hC := (norm_nonneg _).trans hz.image
  have hρ := (norm_nonneg _).trans hz.approx
  have hk := zero_le_one.trans sp.one
  let s := t (n+1)-t n
  have hs : 0 < s := sub_pos.mpr (sol.inc n hi)
  have hs' : s ≤ t (n+1) := sub_le_self _ (sol.time_nonneg hi.le)
  obtain ⟨ha,hy⟩ := sp.euler_split hs (hs'.trans ht) hp (sol.skew _ _) hv
    (joint_mass sol init hγ hi.le).1 hz hm
    ((mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hs') hC).trans ht') hr
  have hu : Real.sqrt (s^p)*‖L (U (n+1))‖ ≤ eulerCost K R*ρ := by
    rw [he,map_add,map_smul,map_sub]
    apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.sqrt_nonneg _)).trans
    rw [norm_smul,Real.norm_eq_abs]
    have hχ := (multiplier sol init hγ hT hi).2
    have hh := mul_le_mul hχ (norm_sub_le (L (P n)) (L v)) (norm_nonneg _)
      ((abs_nonneg _).trans hχ)
    unfold eulerCost
    linarith only [hy,mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg (s^p)),
      mul_le_mul_of_nonneg_left (add_le_add hy ha) ((abs_nonneg _).trans hχ)]
  have hh := pow_le_pow_left₀ (by positivity) hu 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at hh
  unfold highEnergy clipped
  rw [min_eq_left (hn.trans_le sol.starts : n+1 ≤ cut)]
  have h := Real.rpow_le_rpow (sol.time_nonneg hi) (g.start_scale sol.origin sol.inc hn)
    (zero_lt_one.trans sp.lower).le
  rw [Real.mul_rpow (by positivity) hs.le] at h
  exact (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans (by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hh (by positivity))

end CNSAV.Paper
