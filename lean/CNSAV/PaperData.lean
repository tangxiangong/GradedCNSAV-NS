import CNSAV.SAV
import CNSAV.LocalStepBound
import CNSAV.LocalErrorBudget

/-! Discrete Stokes operator, grading inequalities, the numerical stage and
the error quantities of Section 3. All coefficients are uniform upper bounds
on a family of meshes. Time nodes start at zero and the first two intervals
are the starting steps. -/
namespace CNSAV.Paper
open scoped RealInnerProductSpace BigOperators

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The actual discrete Stokes operator as an invertible mass-space map. -/
noncomputable def stokes [FiniteDimensional ℝ V] (J : H ≃L[ℝ] V) : V ≃ₗ[ℝ] V :=
  TimeWeightedEnergy.stokesEquiv (stokesOperator J).toLinearMap (fun v hv => by
    change 0 < ⟪stokesOperator J v,v⟫
    rw [stokesOperator_energy]
    exact pow_pos (norm_pos_iff.mpr (fun hz => hv (J.symm.injective (hz.trans (map_zero J.symm).symm)))) 2)

/-- The Stokes equivalence has the same action as the stiffness representative. -/
@[simp] theorem stokes_apply [FiniteDimensional ℝ V] (J : H ≃L[ℝ] V) (v : V) :
    stokes J v = stokesOperator J v := rfl

/-- Step length at a one-based right node. -/
noncomputable def k (t : ℕ → ℝ) (n : ℕ) : ℝ := t n-t (n-1)

/-- Actual stage at a one-based right node, including the Euler starts. -/
noncomputable def stageValue (cut : ℕ) (t : ℕ → ℝ) (U : ℕ → V) (n : ℕ) : V :=
  CNSAV.stage (velocityWeight cut t (n-1)) (U n) (U (n-1))

/-- Time and step comparability and the power grading, in the normalization
used by the residual budgets. There are `N+2` steps including the two starts. -/
structure Grid (N : ℕ) (t : ℕ → ℝ) (τ α : ℝ) where
  grade : ℝ
  startGrade : ℝ
  stepRatio : ℝ
  nodeRatio : ℝ
  tau_pos : 0 < τ
  alphaLower : (3:ℝ)/4 < α
  alphaUpper : α < 1
  stepRatio_pos : 1 ≤ stepRatio
  nodeRatio_pos : 1 ≤ nodeRatio
  grade_pos : 0 < grade
  maxStep : ∀ i < N+2, k t (i+1) ≤ τ
  upper : ∀ i < N+2, k t (i+1) ≤ grade*τ*(t (i+1))^α
  lower : ∀ i < N+2, τ*(t (i+1))^α ≤ grade*k t (i+1)
  startupGrade : ∀ n, 1 ≤ n → n ≤ 2 → (t n)^(1-α) ≤ startGrade*τ
  adjacentSteps : ∀ j < N, k t (j+3) ≤ stepRatio*k t (j+2) ∧
    k t (j+3) ≤ stepRatio*k t (j+1)
  adjacentNodes : ∀ j < N, t (j+3) ≤ nodeRatio*t (j+2) ∧
    t (j+3) ≤ nodeRatio*t (j+1)

/-- The coefficient for the negative norm in the combined energy. -/
noncomputable def negativeWeight {N t τ α} (g : Grid N t τ α) : ℝ := (g.nodeRatio+3)/4

/-- Combined negative and time-weighted mass error at one node. -/
noncomputable def energy [FiniteDimensional ℝ V] (J : H ≃L[ℝ] V)
    {N t τ α} (g : Grid N t τ α) (e : ℕ → V) (n : ℕ) : ℝ :=
  TimeWeightedEnergy.energy (stokes J) (negativeWeight g) (t n) (e n)

/-- Time-weighted stage stiffness expenditure. -/
noncomputable def gradientBudget (cut : ℕ) (J : H ≃L[ℝ] V) (t : ℕ → ℝ) (e : ℕ → V) (n : ℕ) : ℝ :=
  k t n*t n*‖J.symm (stageValue cut t e n)‖^2

/-- One quarter of the nodal and stage contributions to the error budget. -/
noncomputable def expenditure (cut : ℕ) (J : H ≃L[ℝ] V) (t : ℕ → ℝ) (e : ℕ → V) (n : ℕ) : ℝ :=
  (k t n*‖e n‖^2+gradientBudget cut J t e n)/4

/-- The scalar consistency budget at a regular step. -/
noncomputable def residualSize (t : ℕ → ℝ) (j : ℕ) : ℝ :=
  (k t (j+3)/t (j+3))^2

/-- Upper grading in the right-node indexing of the regular steps. -/
theorem Grid.regularGrade {N t τ α} (g : Grid N t τ α) (j : ℕ) (hj : j < N) :
    k t (j+3) ≤ g.grade*τ*(t (j+3))^α := g.upper (j+2) (by omega)

/-- The true node sequence increases between any two partition indices. -/
theorem nodes_mono {N : ℕ} {t : ℕ → ℝ} (inc : ∀ i < N, t i < t (i+1))
    {m n : ℕ} (hm : m ≤ n) (hn : n ≤ N) : t m ≤ t n := by
  induction n, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact (ih (by omega)).trans (inc n (by omega)).le

/-- The maximum of the previous steps is comparable to the current one. -/
theorem Grid.step_envelope {N t τ α} (g : Grid N t τ α)
    (zero : t 0=0) (inc : ∀ i < N+2, t i < t (i+1)) {n : ℕ} (hn : n < N+2)
    (i : ℕ) (hi : i ≤ n) : t (i+1)-t i ≤ g.grade^2*(t (n+1)-t n) := by
  have h₀ := nodes_mono inc (Nat.zero_le (i+1)) (by omega)
  rw [zero] at h₀
  have hα : 0 ≤ α := by linarith [g.alphaLower]
  have hm := Real.rpow_le_rpow h₀ (nodes_mono inc (Nat.succ_le_succ hi) hn) hα
  have hx := mul_le_mul_of_nonneg_left hm (mul_nonneg g.grade_pos.le g.tau_pos.le)
  have hl := mul_le_mul_of_nonneg_left (g.lower n hn) g.grade_pos.le
  have hu := g.upper i (by omega)
  simp only [k,Nat.add_sub_cancel] at hl hu
  linarith only [hu,hx,hl]

/-- Combined error and accumulated dissipation through a node. -/
noncomputable def combined [FiniteDimensional ℝ V] (J : H ≃L[ℝ] V)
    {N t τ α} (g : Grid N t τ α) (cut : ℕ) (e : ℕ → V) (n : ℕ) : ℝ :=
  energy J g e n + ∑ i ∈ Finset.range n, expenditure cut J t e (i+1)

/-- Velocity error at the endpoints, with the same projected initial datum. -/
noncomputable def err (U ref : ℕ → V) (n : ℕ) := U n-ref n

omit [CompleteSpace V] in
/-- The stage error is the difference of the two stages at either weight. -/
theorem stage_sub (cut : ℕ) (t : ℕ → ℝ) (U ref : ℕ → V) (i : ℕ) :
    stageValue cut t (err U ref) i=stageValue cut t U i-stageValue cut t ref i := by
  unfold stageValue CNSAV.stage err
  module

omit [CompleteSpace V] in
/-- Inside the predicted interval, the stage coincides with the one used
by the combined test after the two starting steps. -/
theorem regular_stage {cut i : ℕ} {t : ℕ → ℝ} (U : ℕ → V)
    (hi : 2 ≤ i) (hic : i < cut) (hs : 0 < t i) (ht : t i < t (i+1)) :
    stageValue cut t U (i+1)=TimeWeightedEnergy.timeStage (t i) (t (i+1)) (U (i+1)) (U i) := by
  simp only [stageValue, Nat.add_sub_cancel, velocityWeight, if_pos hic, weightedTheta,
    if_neg (not_lt.mpr hi), CNSAV.stage, TimeWeightedEnergy.timeStage]
  rw [show 1-t (i+1)/(t (i+1)+t i)=t i/(t (i+1)+t i) by
    field_simp [(by linarith : 0 < t (i+1)+t i).ne']; ring]

omit [CompleteSpace V] in
/-- On both startup steps the stage equals the new endpoint. -/
theorem euler_stage {cut i : ℕ} (t : ℕ → ℝ) (U : ℕ → V)
    (hi : i < 2) (hc : 2 ≤ cut) : stageValue cut t U (i+1)=U (i+1) := by
  simp [stageValue,velocityWeight,hi.trans_le hc,weightedTheta,hi,CNSAV.stage]

/-- The coefficient of the negative norm controls the full norm. -/
theorem negativeWeight_one {N t τ α} (g : Grid N t τ α) : 1 ≤ negativeWeight g := by
  unfold negativeWeight
  linarith [g.nodeRatio_pos]

/-- The common bound on both the nodal SAV error divided by the local
step squared and the correspondingly scaled coefficient deviation. -/
noncomputable def scalarConstant {N t τ α} (g : Grid N t τ α) (γ : ℝ) (u₀ : V) :=
  (1+Real.exp 1)*(SAV.cap u₀+4)*(g.grade^2*γ)^2+γ^2

omit [CompleteSpace V] [InnerProductSpace ℝ V] in
/-- The scalar coefficient is nonnegative. -/
theorem scalarConstant_nonneg {N t τ α} (g : Grid N t τ α) (γ : ℝ) (u₀ : V) :
    0 ≤ scalarConstant g γ u₀ := by
  unfold scalarConstant SAV.cap
  positivity

/-- Applying the exponential estimate to a mesh satisfying the two grading
inequalities does not require monotone time increments. -/
theorem scalar_early [FiniteDimensional ℝ V] {N cut : ℕ} {t : ℕ → ℝ} {τ α γ : ℝ}
    (g : Grid N t τ α) {u₀ : V} {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V}
    {U P : ℕ → V} {S : ℕ → ℝ}
    (sol : WeightedTrajectory (N+2) cut t 1 γ u₀ J B U P S) (hγ : 0 ≤ γ)
    (hT : γ*t (N+2) ≤ 1) {n : ℕ} (hn : n < cut) :
    |SAV.error γ t S (n+1)|+|SAV.deviation γ t S n| ≤
      scalarConstant g γ u₀*(t (n+1)-t n)^2 := by
  have hn' := hn.trans_le sol.last
  exact SAV.initial_local_rate sol zero_le_one hγ hn
    (fun i hi => (mul_le_mul_of_nonneg_left
      (nodes_mono sol.inc (by omega : i+1 ≤ N+2) le_rfl) hγ).trans hT)
    (g.step_envelope sol.origin sol.inc hn')

end CNSAV.Paper
