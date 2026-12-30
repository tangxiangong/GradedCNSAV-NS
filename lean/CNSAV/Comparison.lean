import CNSAV.GradientAssembly

/-! Comparison with a single smooth velocity. All constants here can
be chosen before the spatial mesh. In particular the only bound on the
initial velocity itself is a mass bound. -/

namespace CNSAV.Paper
open scoped RealInnerProductSpace BigOperators
open DiscreteInitial

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {N n i j cut : ℕ} {t : ℕ → ℝ} {τ α K R C p γ a b ρ δ ε : ℝ}
    {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {Z : Seminorm ℝ V}
    {L D : V →ₗ[ℝ] V} {u₀ z : V} {u : ℝ → V} {U P : ℕ → V} {S : ℕ → ℝ}

/-- A projected smooth solenoidal test at distance at most ρ. The
pairing applies after transferring the derivative to the test. -/
structure SmoothTest (J : H ≃L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] V)
    (Z : Seminorm ℝ V) (L : V →ₗ[ℝ] V) (u₀ z : V) (ρ C : ℝ) : Prop where
  /-- Mass error of the approximation. -/
  approx : ‖u₀-z‖ ≤ ρ
  /-- Uniform projected Stokes image. -/
  image : ‖stokesOperator J z‖ ≤ C
  /-- Uniform first order and supremum bounds. -/
  strong : Z z ≤ C
  /-- Bound on the fractional norm of the test. -/
  high : ‖L z‖ ≤ C
  /-- Bound from the essential supremum of the projected gradient. -/
  pairing : ∀ v w, |⟪B v w,z⟫| ≤ C*‖v‖*‖w‖

/-- A modulus of smooth approximation shared by the family of spaces. -/
def Approximable (J : H ≃L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] V)
    (Z : Seminorm ℝ V) (L : V →ₗ[ℝ] V) (u₀ : V) (m : ℝ → ℝ) :=
  ∀ ρ : ℝ, 0 < ρ → ∃ z : V, SmoothTest J B Z L u₀ z ρ (m ρ)

/-- Uniform absolute bound for the SAV multiplier and its deviation. -/
noncomputable def savLimit (R : ℝ) := 1+Real.exp 1*(R+1)

/-- The scalar estimate with the initial squared norm replaced by its
uniform upper bound. -/
noncomputable def savRate (g : Grid N t τ α) (γ R : ℝ) :=
  (1+Real.exp 1)*(1+Real.exp 1^2*(R+1)+4)*(g.grade^2*γ)^2+γ^2

omit [InnerProductSpace ℝ V] [CompleteSpace V] in
/-- Monotonicity of the uniform scalar constant. -/
theorem scalarConstant_le (g : Grid N t τ α) (γ : ℝ) (init : ‖u₀‖^2 ≤ R) :
    scalarConstant g γ u₀ ≤ savRate g γ R := by
  unfold scalarConstant SAV.cap savRate
  gcongr

/-- Oseen coercivity, with the predictor tested against itself. -/
theorem prediction_energy {x y G : V} {s : ℝ}
    (hp : stokesShift J 1 s y+s • G=x) (hg : ⟪G,y⟫=0) :
    ‖y‖^2+2*s*‖J.symm y‖^2 ≤ ‖x‖^2 := by
  have h := congrArg (fun v => ⟪v,y⟫) hp
  change ⟪y+(s*1) • stokesOperator J y+s • G,y⟫=⟪x,y⟫ at h
  rw [inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    stokesOperator_energy,real_inner_self_eq_norm_sq,hg] at h
  nlinarith only [h,real_inner_le_norm x y,sq_nonneg (‖x‖-‖y‖)]

omit [CompleteSpace V] in
/-- The stage lies in a common convex norm ball. -/
theorem stage_bound {v w : V} {θ : ℝ} (hθ : 1/2 ≤ θ ∧ θ ≤ 1)
    (hv : ‖v‖ ≤ C) (hw : ‖w‖ ≤ C) : ‖stage θ v w‖ ≤ C := by
  have h : 0 ≤ θ := by linarith [hθ.1]
  have h' := sub_nonneg.mpr hθ.2
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg h,Real.norm_of_nonneg h']
  linarith only [mul_le_mul_of_nonneg_left hv h,mul_le_mul_of_nonneg_left hw h']

/-- The prediction coefficient is positive on every actual step. -/
theorem shift_positive (cut : ℕ) (ht : 0 ≤ t n) (hi : t n < t (n+1)) :
    0 < velocityWeight cut t n*(t (n+1)-t n) :=
  mul_pos (by linarith [(weights_bounds cut ht hi).1.1]) (sub_pos.mpr hi)

variable (sol : WeightedTrajectory (N+2) cut t 1 γ u₀ J B U P S)
    (init : ‖u₀‖^2 ≤ R) (hγ : 0 ≤ γ) (hT : γ*t (N+2) ≤ 1) (g : Grid N t τ α)
    (sp : Fractional J B Z L D p K)
include sol init hγ

/-- Mass bounds for both components of the joint energy. -/
theorem joint_mass (hi : i ≤ N+2) : ‖U i‖ ≤ R+1 ∧ |S i| ≤ R+1 := by
  have hh := sol.stable zero_le_one hγ hi
  have hR := (sq_nonneg _).trans init
  constructor
  · nlinarith only [hh,init,sq_nonneg (S i),sq_nonneg (‖U i‖-1),hR]
  · rw [abs_le]
    constructor <;> nlinarith only [hh,init,sq_nonneg ‖U i‖,sq_nonneg (S i-1),
      sq_nonneg (S i+1),hR]

/-- The extrapolated velocity is mass bounded also at the two starts. -/
theorem history_mass (hi : n < N+2) :
    ‖history t U n‖ ≤ historyFactor g*(2*(R+1)) := by
  have hR := (sq_nonneg _).trans init
  have h := (joint_mass sol init hγ hi.le).1
  have hF : 1 ≤ historyFactor g := by unfold historyFactor; linarith [g.stepRatio_pos]
  by_cases hn : n < 2
  · rw [history,if_pos hn]
    exact (h.trans (by linarith : R+1 ≤ 2*(R+1))).trans
      (le_mul_of_one_le_left (by positivity) hF)
  apply (g.history_le sol.origin sol.inc (le_of_not_gt hn) hi (normSeminorm ℝ V) U).trans
  exact mul_le_mul_of_nonneg_left
    (show ‖U n‖+‖U (n-1)‖ ≤ 2*(R+1) by
      linarith [(joint_mass sol init hγ (by omega : n-1 ≤ N+2)).1])
    (zero_le_one.trans hF)

include hT

/-- The two scalar weights in the SAV load are controlled by joint stability. -/
theorem multiplier (hi : n < N+2) :
    |beta γ t n*scalarStage (savWeight n) (S (n+1)) (S n)| ≤ savLimit R ∧
    |SAV.deviation γ t S n| ≤ savLimit R := by
  have hh := (weights_bounds cut (sol.time_nonneg hi.le) (sol.inc n hi)).2
  have x := (joint_mass sol init hγ hi).2
  have y := (joint_mass sol init hγ hi.le).2
  have hs : |scalarStage (savWeight n) (S (n+1)) (S n)| ≤ R+1 :=
    stage_bound (V := ℝ) hh x y
  have hb := SAV.beta_bounds hγ (sol.time_nonneg hi.le) (sol.inc n hi).le
    ((mul_le_mul_of_nonneg_left (nodes_mono sol.inc hi le_rfl) hγ).trans hT)
  have hm := mul_le_mul (show |beta γ t n| ≤ Real.exp 1 by
    rw [abs_of_nonneg (zero_le_one.trans hb.1)]; exact hb.2) hs
    (abs_nonneg _) (Real.exp_pos _).le
  rw [← abs_mul] at hm
  unfold SAV.deviation savLimit
  exact ⟨by linarith only [hm],(abs_sub _ _).trans (by rw [abs_one]; linarith only [hm])⟩

/-- Cost of the two terms in one smooth test. -/
noncomputable def smoothCost (g : Grid N t τ α) (R C : ℝ) :=
  (R+1)*C+savLimit R*(C*(historyFactor g*(2*(R+1)))*(R+1))

/-- Bound every predicted momentum equation using a single projection. -/
theorem comparison_test (hz : SmoothTest J B Z L u₀ z ρ C) (hn : n < cut) :
    smoothTest J B cut γ t S U P z n ≤ smoothCost g R C := by
  have hi := hn.trans_le sol.last
  have hR := (sq_nonneg _).trans init
  have hC := (norm_nonneg _).trans hz.image
  have hc := shift_positive cut (sol.time_nonneg hi.le) (sol.inc n hi)
  have hp := prediction_energy (sol.oseen n hn) (sol.skew _ _)
  have hy := (joint_mass sol init hγ hi.le).1
  have hv : ‖P n‖ ≤ R+1 := by
    apply le_trans _ hy
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (le_trans (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) hc.le)
        (sq_nonneg _))) hp)
  have hw : ‖stageValue cut t U (n+1)‖ ≤ R+1 :=
    stage_bound (weights_bounds cut (sol.time_nonneg hi.le) (sol.inc n hi)).1
      (joint_mass sol init hγ hi).1 hy
  have h₁ := mul_le_mul hw hz.image (norm_nonneg _) (by positivity)
  have h₂ := (hz.pairing (history t U n) (P n)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (history_mass sol init hγ g hi) hC) hv
      (norm_nonneg _) (mul_nonneg hC ((norm_nonneg _).trans (history_mass sol init hγ g hi))))
  apply add_le_add ((real_inner_le_norm _ _).trans h₁)
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul (multiplier sol init hγ hT hi).1 h₂ (abs_nonneg _)
    (by unfold savLimit; positivity)

/-- Comparison constant for the initial predicted interval. -/
noncomputable def comparisonCost (g : Grid N t τ α) (γ R C : ℝ) :=
  2*(smoothCost g R C+γ+savRate g γ R*t (N+2))

/-- Joint smallness of the mass difference and the stage dissipation,
with all dependence on the projection isolated in ρ and C. -/
theorem comparison_sum [FiniteDimensional ℝ V] (hz : SmoothTest J B Z L u₀ z ρ C)
    (hi : i ≤ cut) :
    ‖U i-z‖^2+2*(∑ n ∈ Finset.range i, stageCost J cut t U n) ≤
      ρ^2+comparisonCost g γ R C*t i := by
  apply (comparison g sol hγ hT hi z hz.approx
    (fun _ hn => comparison_test sol init hγ hT g hz (hn.trans_le hi))).trans
  have h := mul_le_mul_of_nonneg_right (scalarConstant_le g γ init)
    (sol.time_nonneg le_rfl)
  unfold comparisonCost
  linarith only [mul_le_mul_of_nonneg_right h (sol.time_nonneg (hi.trans sol.last))]

end CNSAV.Paper
