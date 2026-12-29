import CNSAV.NodalGradient
import CNSAV.PaperTheorem

/-! The estimates in terms of the individual step τₙ, written k t n in Lean. -/

namespace CNSAV.Paper
open scoped RealInnerProductSpace BigOperators

variable {H V W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Apply the lower grading inequality once per power of the maximum step. -/
theorem local_step_power {t τ α d k : ℝ} (ht : 0 < t) (hτ : 0 < τ)
    (grade : τ*t^α ≤ d*k) (m : ℕ) (b : ℝ) :
    τ^m*t^((m:ℝ)*α-b) ≤ d^m*k^m*t^(-b) := by
  have hf : t^((m:ℝ)*α-b) = (t^α)^m*t^(-b) := by
    rw [sub_eq_add_neg, Real.rpow_add ht, mul_comm (m:ℝ), Real.rpow_mul_natCast ht.le]
  rw [hf,← mul_assoc,← mul_pow,← mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) grade m) (by positivity)

/-- The left side of the error estimate with the discrete negative norm,
nodal mass errors and the accumulated stage gradient errors. -/
noncomputable def nodalEnergy [FiniteDimensional ℝ V] (J : H ≃L[ℝ] V)
    (cut : ℕ) (t : ℕ → ℝ) (e : ℕ → V) (n : ℕ) : ℝ :=
  TimeWeightedEnergy.negSq (stokes J) (e n) + t n*‖e n‖^2 +
  ∑ i ∈ Finset.range n,
    (k t (i+1)*‖e (i+1)‖^2 + k t (i+1)*t (i+1)*‖J.symm (stageValue cut t e (i+1))‖^2)

/-- Compare the unscaled expression in the article with the combined test,
including its positive negative-norm coefficient and stage dissipation. -/
theorem energy_control [FiniteDimensional ℝ V] {N t τ α} (g : Grid N t τ α)
    (cut : ℕ) (J : H ≃L[ℝ] V) (e : ℕ → V) {n : ℕ} (ht : 0 ≤ t n) :
    0 ≤ energy J g e n ∧ nodalEnergy J cut t e n ≤
      4*combined J g cut e n := by
  have hn : 0 ≤ TimeWeightedEnergy.negSq (stokes J) (e n) := by
    change 0 ≤ ⟪e n,(stokes J).symm (e n)⟫
    rw [← (stokes J).apply_symm_apply (e n),(stokes J).symm_apply_apply,
      stokes_apply,stokesOperator_energy]
    positivity
  have hc : 1 ≤ negativeWeight g := by
    unfold negativeWeight
    linarith only [g.nodeRatio_pos]
  have hm := mul_nonneg ht (sq_nonneg ‖e n‖)
  have he := le_mul_of_one_le_left hn hc
  have eq : nodalEnergy J cut t e n = TimeWeightedEnergy.negSq (stokes J) (e n) +
      t n*‖e n‖^2 + 4*∑ i ∈ Finset.range n, expenditure cut J t e (i+1) := by
    unfold nodalEnergy
    rw [Finset.mul_sum]
    refine congrArg (_ + ·) (Finset.sum_congr rfl ?_)
    intro i _
    unfold expenditure gradientBudget
    ring
  rw [eq]
  unfold combined energy TimeWeightedEnergy.energy
  constructor <;> linarith only [hn,he,hm]

variable {N cut j : ℕ} {t : ℕ → ℝ} {τ α γ : ℝ} {u₀ : V}
    {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {U P ref M F : ℕ → V}
    {S : ℕ → ℝ} {g : Grid N t τ α} {c : Controls}
    (sol : WeightedTrajectory (N+2) cut t 1 γ u₀ J B U P S)
    (data : AnalyticInputs J B g c cut j u₀ U ref M F P S γ)

/-- The cutoff and the restart separation give a single comparison for
the clipped weight of the gradient argument. -/
noncomputable def clipRatio (_g : Grid N t τ α) (c : Controls) :=
  1+t (N+2)/c.a

/-- Bound for the endpoint scalar with the local step size on either
side of the final prediction. -/
noncomputable def savConstant (g : Grid N t τ α) (c : Controls) (γ : ℝ) (u₀ : V) :=
  scalarConstant g γ u₀+Real.sqrt (tailRate g c γ u₀)*(g.grade/c.a^α)^2

include sol in
/-- Nonnegative real weight in all three velocity estimates. -/
theorem timeConstant_nonneg (g : Grid N t τ α) (c : Controls) :
    0 ≤ timeConstant g c γ u₀ :=
  (rate_constants sol g c).1.trans (timeConstant_lower sol g c)

include sol data in
/-- The true and clipped times are uniformly comparable even on the
first step after the switch. -/
theorem clip_comparison {n : ℕ} (hn : n ≤ N+2) :
    t n ≤ clipRatio g c*clipped cut t n := by
  have ht := sol.time_nonneg hn
  have hT := sol.time_nonneg (le_refl (N+2))
  have ha := c.separated
  unfold clipRatio clipped
  rcases le_total n cut with h | h
  · rw [min_eq_left h]
    exact le_mul_of_one_le_left ht (le_add_of_nonneg_right (by positivity))
  · rw [min_eq_right h]
    have hc := after_restart sol data ((Nat.sub_le _ _).trans data.before) sol.last
    have hp := sol.time_nonneg sol.last
    have hm := mul_le_mul_of_nonneg_left hc (div_nonneg hT ha.le)
    rw [div_mul_cancel₀ _ ha.ne'] at hm
    linarith only [hp,hm,nodes_mono sol.inc hn le_rfl]

variable [FiniteDimensional ℝ V] (hγ : 0 < γ) (hT : γ*t (N+2) ≤ 1)
    (small : 6*c.b*τ ≤ 1/2) (hτ : τ ≤ restartThreshold g c γ u₀)

include sol data hγ hT small hτ

/-- Second order for the prescribed exponential scalar on every single
step, including both startups and the CN tail. -/
theorem scalar_convergence {n : ℕ} (hn : 1 ≤ n) (hN : n ≤ N+2) :
    |SAV.error γ t S n| ≤ savConstant g c γ u₀*(k t n)^2 := by
  have hsc := scalarConstant_nonneg g γ u₀
  have hl := (rate_constants sol g c).2.2
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rcases lt_or_ge i cut with early | late
  · have h := scalar_early g sol hγ.le hT early
    unfold savConstant
    rw [add_mul]
    exact ((le_add_of_nonneg_right (abs_nonneg _)).trans h).trans
      (le_add_of_nonneg_right (by positivity))
  · have h := after_prediction sol data hγ hT small (by omega : cut ≤ i+1) hN
      (histories sol data hγ hT small hτ hN)
    have hs := (tail_parts sol hN (err U ref) (SAV.error γ t S) τ).2.1.trans h
    have hsq : |SAV.error γ t S (i+1)| ≤ Real.sqrt (tailRate g c γ u₀)*τ^2 := by
      apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
      rw [sq_abs,mul_pow,Real.sq_sqrt hl]
      unfold joint at hs
      linarith only [hs,sq_nonneg ‖err U ref (i+1)‖]
    have ha := c.separated
    have ht := after_restart sol data ((Nat.sub_le j 1).trans
      (data.before.trans (late.trans (Nat.le_succ _)))) hN
    have hgrade := (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ha.le ht (by linarith [g.alphaLower] : 0 ≤ α)) g.tau_pos.le).trans
      (g.lower i hN)
    have hw : τ ≤ g.grade/c.a^α*k t (i+1) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (Real.rpow_pos_of_pos ha α)]
      exact hgrade
    have hstep := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ g.tau_pos.le hw 2)
      (Real.sqrt_nonneg (tailRate g c γ u₀))
    unfold savConstant
    rw [add_mul]
    rw [mul_pow,← mul_assoc] at hstep
    exact (hsq.trans hstep).trans (le_add_of_nonneg_left (by positivity))

/-- One constant controls the perturbation of the convective coefficient
on every regular interval, measured in units of the local squared ratio. -/
noncomputable def perturbationCost (g : Grid N t τ α) (c : Controls) (γ : ℝ) (u₀ : V) :=
  (Real.exp 1*savConstant g c γ u₀*(1+g.grade^4)+γ^2)*(t (N+2))^2

/-- After the switch, use the actual scalar errors at both endpoints
and the discrete time grading to estimate the deviation from one. -/
theorem coefficient_rate {n : ℕ} (hn : 2 ≤ n) (hN : n < N+2) :
    |SAV.deviation γ t S n| ≤ perturbationCost g c γ u₀*((t (n+1)-t n)/t (n+1))^2 := by
  let k' := t (n+1)-t n
  let L := savConstant g c γ u₀
  have h₀ := scalarConstant_nonneg g γ u₀
  have hL : 0 ≤ L := by unfold L savConstant; positivity
  have ho := scalar_convergence sol data hγ hT small hτ (by omega : 1 ≤ n) hN.le
  have hs := scalar_convergence sol data hγ hT small hτ (by omega : 1 ≤ n+1) hN
  have ht := sol.inc n hN
  have hnn := sol.time_nonneg hN.le
  have ht' := hnn.trans_lt ht
  have htime := nodes_mono sol.inc hN le_rfl
  have hγt := (mul_le_mul_of_nonneg_left htime hγ.le).trans hT
  have hb := SAV.beta_bounds hγ.le hnn ht.le hγt
  have hε := (SAV.consistency hγ.le hnn ht.le hγt).1
  have hprev := g.step_envelope sol.origin sol.inc hN (n-1) (Nat.sub_le _ _)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hprev
  have hk : 0 ≤ k t n := sub_nonneg.mpr (nodes_mono sol.inc (Nat.sub_le _ _) hN.le)
  have hprev' := ho.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk hprev 2) hL)
  let z := SAV.error γ t S
  have herr : |(z (n+1)+z n)/2| ≤ L*(1+g.grade^4)*k'^2 := by
    have h := abs_add_le (z (n+1)) (z n)
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    change |z (n+1)| ≤ L*k'^2 at hs
    change |z n| ≤ L*(g.grade^2*k')^2 at hprev'
    linarith only [hs,hprev',h,abs_nonneg (z (n+1)),abs_nonneg (z n)]
  have he : SAV.deviation γ t S n=beta γ t n*((z (n+1)+z n)/2)+SAV.offset γ t n := by
    unfold SAV.deviation SAV.offset SAV.sample z SAV.error scalarStage
    rw [savWeight,if_neg (not_lt.mpr hn)]
    ring
  have h₁ := abs_add_le (beta γ t n*((z (n+1)+z n)/2)) (SAV.offset γ t n)
  rw [← he,abs_mul,abs_of_nonneg (by linarith [hb.1] : 0 ≤ beta γ t n)] at h₁
  have h₂ := mul_le_mul hb.2 herr (abs_nonneg _) (Real.exp_pos _).le
  have h₃ : |SAV.deviation γ t S n| ≤ (Real.exp 1*L*(1+g.grade^4)+γ^2)*k'^2 := by
    change _ ≤ (k'*γ)^2 at hε
    linarith only [h₁,h₂,hε]
  have hsq : k'^2 ≤ (t (N+2))^2*(k'/t (n+1))^2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ ht'.le htime 2) (sq_nonneg (k'/t (n+1))))
    field_simp
    exact le_rfl
  exact (h₃.trans (mul_le_mul_of_nonneg_left hsq (by positivity))).trans_eq
    (mul_assoc _ _ _).symm

end CNSAV.Paper
