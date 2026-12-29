import CNSAV.GradientLoad

/-! Summation of the quadrature and history costs for the new
second-order gradient estimate. -/
namespace CNSAV.Paper
open scoped BigOperators

private theorem shifted_sums (x : ℕ → ℝ) (m : ℕ)
    (positive : ∀ i, 1 ≤ i → i ≤ m+2 → 0 ≤ x i) :
    (∑ j ∈ Finset.range m, (x (j+3)+x (j+2)+x (j+1))) ≤
      3*∑ j ∈ Finset.range (m+2), x (j+1) := by
  have h₁ := Finset.sum_range_succ' (fun j => x (j+1)) (m+1)
  have h₂ := Finset.sum_range_succ' (fun j => x (j+2)) m
  have h₃ := Finset.sum_range_succ (fun j => x (j+1)) (m+1)
  have h₄ := Finset.sum_range_succ (fun j => x (j+1)) m
  have h₅ := Finset.sum_range_succ (fun j => x (j+2)) m
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  linarith only [h₁,h₂,h₃,h₄,h₅,positive 1 (by omega) (by omega),
    positive 2 (by omega) (by omega),positive (m+2) (by omega) le_rfl,
    positive (m+1) (by omega) (by omega)]

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {N cut j : ℕ} {t : ℕ → ℝ} {τ α γ : ℝ} {u₀ : V}
    {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {U P ref M F : ℕ → V}
    {S : ℕ → ℝ} {g : Grid N t τ α} {c : Controls}
    (sol : WeightedTrajectory (N+2) cut t 1 γ u₀ J B U P S)
    (data : AnalyticInputs J B g c cut j u₀ U ref M F P S γ)
    (high : GradientInputs J B g cut U ref M F)

include sol high in
/-- Derive the diffusion defect from the differentiable Stokes curve.
No estimate of its quadrature error is imposed on the trajectory. -/
theorem diffusion_consistency {l : ℕ} (hl : l < N) :
    diffusionCost J cut t ref M (l+2) ≤ (3*high.R)^2*(residualSize t l)^2 := by
  have hi := sol.inc (l+2) (by omega)
  have hs := sol.time_nonneg (by omega : l+2 ≤ N+2)
  have smooth := high.smooth l hl
  have h := weighted_stokes_mean high.curve high.first high.second
    (stokesOperator J (M (l+2))) (cut := cut) (by omega : 2 ≤ l+2) hs hi
    (zero_le_one.trans high.one)
    (fun x hx => (smooth x hx).1) (fun x hx => (smooth x hx).2.1)
    (smooth _ (Set.left_mem_Icc.mpr hi.le)).2.2.1 (fun x hx => (smooth x hx).2.2.2)
    (high.means l hl)
  rw [high.samples (l+2+1) (by omega) (by omega),high.samples (l+2) (by omega) (by omega)] at h
  simpa only [diffusionCost,residualSize,k,stageValue,Nat.add_sub_cancel,stage,map_sub,
    map_add,map_smul] using h

include sol in
/-- Use step comparability to pay the two historical mass terms with
the same dissipation as in the velocity estimate. -/
theorem history_sum (g : Grid N t τ α) (e : ℕ → V) {m : ℕ} (hm : m ≤ N) :
    (∑ l ∈ Finset.range m, (gradientBudget cut J t e (l+3)+k t (l+3)*pastMass e (l+2))) ≤
      12*g.stepRatio*∑ i ∈ Finset.range (m+2), expenditure cut J t e (i+1) := by
  let X := expenditure cut J t e
  have hk (i : ℕ) (hi : i ≤ m+2) : 0 ≤ k t i :=
    sub_nonneg.mpr (nodes_mono sol.inc (Nat.sub_le _ _) (by omega))
  have hg (i : ℕ) (hi : i ≤ m+2) : 0 ≤ gradientBudget cut J t e i :=
    mul_nonneg (mul_nonneg (hk i hi) (sol.time_nonneg (by omega))) (sq_nonneg _)
  have hX (i : ℕ) (hi : i ≤ m+2) : 0 ≤ X i :=
    div_nonneg (add_nonneg (mul_nonneg (hk i hi) (sq_nonneg _)) (hg i hi)) (by norm_num)
  have hR := g.stepRatio_pos
  have hR₀ := zero_le_one.trans hR
  have each (l : ℕ) (hl : l ∈ Finset.range m) :
      gradientBudget cut J t e (l+3)+k t (l+3)*pastMass e (l+2) ≤
        4*g.stepRatio*(X (l+3)+X (l+2)+X (l+1)) := by
    have h := Finset.mem_range.mp hl
    obtain ⟨h₁,h₂⟩ := g.adjacentSteps l (by omega)
    have h₃ := le_mul_of_one_le_left (hg (l+3) (by omega)) hR
    have h₄ := mul_nonneg hR₀ (mul_nonneg (hk (l+3) (by omega)) (sq_nonneg ‖e (l+3)‖))
    have h₅ := mul_nonneg hR₀ (hg (l+2) (by omega))
    have h₆ := mul_nonneg hR₀ (hg (l+1) (by omega))
    unfold X expenditure pastMass
    rw [show l+2-1=l+1 by omega]
    linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg ‖e (l+2)‖),
      mul_le_mul_of_nonneg_right h₂ (sq_nonneg ‖e (l+1)‖),h₃,h₄,h₅,h₆]
  have h := Finset.sum_le_sum each
  rw [← Finset.mul_sum] at h
  have hs := shifted_sums X m (fun i _ hi => hX i hi)
  exact (h.trans (mul_le_mul_of_nonneg_left hs (by positivity))).trans_eq (by unfold X; ring)

/-- Coefficient of the total summable source in the gradient equation. -/
noncomputable def gradSourceCost (g : Grid N t τ α) (c : Controls) (γ : ℝ) (u₀ : V) (R : ℝ) :=
  ((3*R)^2+1)*g.grade^4/(4*α-3)+12*g.stepRatio*timeConstant g c γ u₀

variable [FiniteDimensional ℝ V] (hγ : 0 < γ) (hT : γ*t (N+2) ≤ 1)
    (small : 6*c.b*τ ≤ 1/2) (hτ : τ ≤ restartThreshold g c γ u₀)

include sol data high hγ hT small hτ in
/-- Combining the genuine low-order estimate with consistency yields
the fourth-order bound for the sum of the squared gradient sources. -/
theorem grad_source_sum {m : ℕ} (hm : m ≤ N) :
    (∑ l ∈ Finset.range m, gradSource J cut t U ref M l) ≤
      gradSourceCost g c γ u₀ high.R*τ^4*(t (m+2))^(4*α-3) := by
  have hN : m+2 ≤ N+2 := by omega
  have hv := nonlinear_convergence sol data hγ hT small hτ (by omega : 1 ≤ m+2) hN
  have he := (energy_control g cut J (err U ref) (sol.time_nonneg hN)).1
  unfold combined at hv
  have hsum := history_sum sol g (err U ref) hm
  have hh := hsum.trans (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_left he).trans hv) (mul_nonneg (by norm_num) (zero_le_one.trans g.stepRatio_pos)))
  let b := fun l => k t (l+3)*(diffusionCost J cut t ref M (l+2)+(residualSize t l)^2)
  let R := (3*high.R)^2+1
  have hR : 0 ≤ R := by unfold R; positivity
  have hl := graded_residual_sum m t b g.alphaLower g.alphaUpper.le hR
    (fun l hlo => ⟨sol.time_nonneg (by omega),(sol.inc (l+2) (by omega)).le,
      (sol.time_nonneg (by omega)).trans_lt (sol.inc (l+2) (by omega))⟩)
    (fun l hlo => g.regularGrade l (by omega)) (fun l hlo => by
      have hp := diffusion_consistency sol high (by omega : l < N)
      have hk : 0 ≤ k t (l+3) := sub_nonneg.mpr (sol.inc (l+2) (by omega)).le
      apply (mul_le_mul_of_nonneg_left (add_le_add hp (le_refl ((residualSize t l)^2))) hk).trans_eq
      unfold R residualSize k
      rw [show l+3-1=l+2 by omega]
      ring)
  have hμ : 0 < 4*α-3 := by linarith [g.alphaLower]
  have hl' : (∑ l ∈ Finset.range m, b l) ≤ R*g.grade^4/(4*α-3)*τ^4*(t (m+2))^(4*α-3) :=
    hl.trans (mul_le_mul_of_nonneg_left
      (sub_le_self _ (Real.rpow_nonneg (sol.time_nonneg (by omega : 2 ≤ N+2)) _)) (by positivity))
  have identity (l : ℕ) : gradSource J cut t U ref M l =
      b l+(gradientBudget cut J t (err U ref) (l+3)+k t (l+3)*pastMass (err U ref) (l+2)) := by
    unfold gradSource gradientBudget b
    dsimp only
    ring
  simp_rw [identity]
  rw [Finset.sum_add_distrib]
  exact (add_le_add hl' hh).trans_eq (by unfold gradSourceCost R; ring)

/-- Coefficient for the first two gradients and all later source terms. -/
noncomputable def gradientDataCost (g : Grid N t τ α) (c : Controls) (γ : ℝ) (u₀ : V) (R D : ℝ) :=
  c.R^2*g.startGrade^4+
  gradLoadCost R D (perturbationCost g c γ u₀)*gradSourceCost g c γ u₀ R

/-- Uniform coefficient of the squared error in the time-weighted gradient. -/
noncomputable def gradientRate (g : Grid N t τ α) (c : Controls) (γ : ℝ) (u₀ : V) (R D : ℝ) :=
  (clipRatio g c)^2 * (2*gradientDataCost g c γ u₀ R D)*Real.exp (4*(8*R)*t (N+2))

omit [FiniteDimensional ℝ V] in
include sol in
/-- Both initial gradient bounds follow from the two regularity bounds,
without using a discrete derivative of the initial value. -/
theorem gradient_start (g : Grid N t τ α) (c : Controls)
    (bounds : Startup.Inputs J B t u₀ U ref c.R)
    {i : ℕ} (hi : 1 ≤ i) (hu : i ≤ 2) :
    gradEnergy cut J t (err U ref) i ≤ c.R^2*g.startGrade^4*τ^4*(t i)^(4*α-3) := by
  have ht : 0 < t i := by
    have h₁ := sol.inc 0 (by omega)
    rw [sol.origin] at h₁
    exact h₁.trans_le (nodes_mono sol.inc hi (by omega))
  have hg := bounds.grad (i-1) (by omega)
  rw [Nat.sub_add_cancel hi] at hg
  have hw : Real.sqrt (t i)*‖J.symm (err U ref i)‖ ≤ c.R := by
    rw [err,map_sub]
    exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.sqrt_nonneg _)).trans hg
  have hs := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hw 2
  rw [mul_pow,Real.sq_sqrt ht.le] at hs
  refine local_error_startup_budget ht le_rfl g.alphaLower.le (sq_nonneg c.R)
    (g.startupGrade i hi hu) ?_
  rw [gradEnergy,clipped,min_eq_left (hu.trans sol.starts)]
  linarith only [mul_le_mul_of_nonneg_left hs ht.le]

omit [FiniteDimensional ℝ V] in
include sol high in
/-- Nonnegative explicit constants of the squared gradient bound. -/
theorem gradient_constants (c : Controls) :
    0 ≤ gradLoadCost high.R high.D (perturbationCost g c γ u₀) ∧
    0 ≤ gradSourceCost g c γ u₀ high.R ∧
    0 ≤ gradientDataCost g c γ u₀ high.R high.D ∧
    0 ≤ gradientRate g c γ u₀ high.R high.D := by
  have hμ : 0 < 4*α-3 := by linarith [g.alphaLower]
  have hR := zero_le_one.trans high.one
  have hD := high.positive
  have hstep := zero_le_one.trans g.stepRatio_pos
  have hC := timeConstant_nonneg sol g c
  have h₁ : 0 ≤ gradLoadCost high.R high.D (perturbationCost g c γ u₀) := by
    unfold gradLoadCost; positivity
  have h₂ : 0 ≤ gradSourceCost g c γ u₀ high.R := by unfold gradSourceCost; positivity
  have h₃ : 0 ≤ gradientDataCost g c γ u₀ high.R high.D := by unfold gradientDataCost; positivity
  exact ⟨h₁,h₂,h₃,by unfold gradientRate; positivity⟩

include sol data high hγ hT small hτ

/-- The full time-weighted gradient estimate on both sides of the cutoff. -/
theorem nodal_gradient_energy {m : ℕ} (hm : 1 ≤ m) (hn : m ≤ N+2) :
    (t m)^2*‖J.symm (err U ref m)‖^2 ≤
      gradientRate g c γ u₀ high.R high.D*τ^4*(t m)^(4*α-3) := by
  let G := gradEnergy cut J t (err U ref)
  let C := gradLoadCost high.R high.D (perturbationCost g c γ u₀)
  let D := gradientDataCost g c γ u₀ high.R high.D
  let μ := 4*α-3
  let source := fun l => C*gradSource J cut t U ref M l
  obtain ⟨hC,hF,hD,_⟩ := gradient_constants sol high c
  have hR := zero_le_one.trans high.one
  have hμ : 0 < μ := by unfold μ; linarith [g.alphaLower]
  have hμ₁ : μ ≤ 1 := by unfold μ; linarith [g.alphaUpper]
  have ht (i : ℕ) (hi : 1 ≤ i) (hu : i ≤ N+2) : 0 < t i := by
    have ht₁ := sol.inc 0 (by omega)
    rw [sol.origin] at ht₁
    exact ht₁.trans_le (nodes_mono sol.inc hi hu)
  have hstart (i : ℕ) (hi : 1 ≤ i) (hu : i ≤ 2) : G i ≤ D*τ^4*(t i)^μ := by
    have hp : c.R^2*g.startGrade^4 ≤ D := le_add_of_nonneg_right (mul_nonneg hC hF)
    exact (gradient_start sol g c data.startup hi hu).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (by positivity))
        (Real.rpow_nonneg (ht i hi (by omega)).le _))
  have budget (l : ℕ) (hl : l ≤ N) :
      G 2+(∑ i ∈ Finset.range l, source i) ≤ D*τ^4*(t (l+2))^μ := by
    have h₀ := gradient_start sol g c data.startup (by omega : 1 ≤ 2) le_rfl
    have htime := Real.rpow_le_rpow (ht 2 (by omega) (by omega)).le
      (nodes_mono sol.inc (by omega : 2 ≤ l+2) (by omega)) hμ.le
    have ho := h₀.trans (mul_le_mul_of_nonneg_left htime (by positivity))
    have hs := grad_source_sum sol data high hγ hT small hτ hl
    unfold source
    rw [← Finset.mul_sum]
    apply (add_le_add ho (mul_le_mul_of_nonneg_left hs hC)).trans_eq
    unfold D gradientDataCost μ
    ring
  have hbound : G m ≤ 2*(D*τ^4)*gradientWeight μ (8*high.R) (t m) := by
    refine gradient_comparison t G source hμ hμ₁ (by positivity) (mul_nonneg hD (by positivity))
      ht sol.inc hstart budget ?_ m hm hn
    intro l hl
    exact gradient_step sol high hl (data.integrated (l+2) (by omega) (by omega))
      (coefficient_rate sol data hγ hT small hτ (by omega : 2 ≤ l+2) (by omega))
  have hcomp := pow_le_pow_left₀ (ht m hm hn).le (clip_comparison sol data hn) 2
  rw [mul_pow] at hcomp
  have hg := mul_le_mul_of_nonneg_right hcomp (sq_nonneg ‖J.symm (err U ref m)‖)
  rw [mul_assoc] at hg
  have htime := nodes_mono sol.inc hn le_rfl
  have hp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htime
    (show 0 ≤ 4*(8*high.R) by positivity))
  have hv := Real.rpow_nonneg (ht m hm hn).le μ
  have h₀ := mul_le_mul_of_nonneg_left hp hv
  have h₁ := hbound.trans (mul_le_mul_of_nonneg_left h₀ (by unfold D; positivity))
  exact (hg.trans (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _))).trans_eq
    (by unfold gradientRate D μ; ring)

/-- Second order in the local time step for the actual nodal velocity
gradient. The exponent of the time singularity is exactly 5/2. -/
theorem nodal_gradient_rate {m : ℕ} (hm : 1 ≤ m) (hn : m ≤ N+2) :
    ‖J.symm (err U ref m)‖ ≤ Real.sqrt (gradientRate g c γ u₀ high.R high.D)*
      g.grade^2*(k t m)^2*(t m)^(-(5/2:ℝ)) := by
  have ht : 0 < t m := by
    have h := sol.inc 0 (by omega)
    rw [sol.origin] at h
    exact h.trans_le (nodes_mono sol.inc hm hn)
  have hg : τ*(t m)^α ≤ g.grade*k t m := by
    simpa only [Nat.sub_add_cancel hm] using g.lower (m-1) (by omega)
  have hD := (gradient_constants sol high c).2.2.2
  have h := nodal_gradient_energy sol data high hγ hT small hτ hm hn
  have h₄ := local_step_power ht g.tau_pos hg 4 3
  norm_num only [Nat.cast_ofNat] at h₄
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hD,← Real.rpow_mul_natCast ht.le,
    show -(5/2:ℝ)*(2:ℕ) = -5 by norm_num]
  apply le_of_mul_le_mul_left _ (show 0 < (t m)^2 by positivity)
  have hs : (t m)^2*(t m)^(-(5:ℝ))=(t m)^(-(3:ℝ)) := by
    rw [← Real.rpow_two,← Real.rpow_add ht]; norm_num
  apply h.trans
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left h₄ hD).trans_eq
  rw [← hs]
  ring

end CNSAV.Paper
