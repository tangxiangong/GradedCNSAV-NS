import CNSAV.TimeRates

/-! Close the continuation before constructing the gradient inputs.
No gradient estimate at a new velocity is used as a premise in this
construction. -/

namespace CNSAV.Paper
open scoped RealInnerProductSpace BigOperators
open DiscreteInitial

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {N n i j cut : ℕ} {t : ℕ → ℝ} {τ α K R C p γ a b ρ δ ε : ℝ}
    {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {Z : Seminorm ℝ V}
    {L D : V →ₗ[ℝ] V} {u₀ z : V} {u : ℝ → V} {U P : ℕ → V} {S : ℕ → ℝ}

/-- Bound on each weighted strong norm, using the early estimates or
the error bound from the closed induction. -/
noncomputable def nodeCap (_g : Grid N t τ α) (K R p δ : ℝ) :=
  max (Real.sqrt (strongCost K R p*δ^(1/p)))
    (Real.sqrt (t (N+2))+K*Flow.pointCap 2 K R)

/-- Bound for the two old velocity terms in the gradient residual. -/
noncomputable def priorCap (g : Grid N t τ α) (K R p δ : ℝ) :=
  2*historyFactor g*Real.sqrt g.nodeRatio*nodeCap g K R p δ

/-- The seven constants determined by the bounds of the two tests. -/
noncomputable def closedConstants (g : Grid N t τ α) (γ K R δ : ℝ)
    (hp : 1 < p) (ha : 0 < a) :=
  let c := controls g K R δ hp ha
  let Y := priorCap g K R p δ
  timeConstants g c γ K R (gradientCap g K R Y a) (transportCost g p K R Y a)

variable {g : Grid N t τ α} (sol : WeightedTrajectory (N+2) cut t 1 γ u₀ J B U P S)
    (init : ‖u₀‖^2 ≤ R) (hγ : 0 < γ) (f : Flow J B u₀ u) (sp : Fractional J B Z L D p K)
include sol init hγ f sp

/-- Gluing the small-time and separated bounds supplies the two
history hypotheses in the direct gradient test. -/
theorem prior_after_continuation (e : Early g L Z U j cut p δ ε)
    (old : ∀ i, j < i → i ≤ N+2 → Z (err U (u ∘ t) i) ≤ 1) :
    PriorBounds Z t U N (priorCap g K R p δ) := by
  apply prior_of_nodes sol g Z
  intro i lo hi
  rcases le_or_gt i j with hl|hl
  · exact (e.strong sol init hγ.le sp lo hl).trans (le_max_left _ _)
  have ht : 0 < t i := by
    have h := sol.inc 0 (by omega)
    rw [sol.origin] at h
    exact h.trans_le (nodes_mono sol.inc lo hi)
  have h₁ := (sp.toVelocityEstimates.reference f init ht).2
  have h₂ := (mul_le_mul (Real.sqrt_le_sqrt (nodes_mono sol.inc hi le_rfl))
    (old i hl hi) (apply_nonneg _ _) (Real.sqrt_nonneg _)).trans_eq (mul_one _)
  have h₃ : Z (U i) ≤ Z (err U (u ∘ t) i)+Z (u (t i)) := by
    simpa only [err,Function.comp_apply,sub_add_cancel] using
      map_add_le_add Z (err U (u ∘ t) i) (u (t i))
  apply le_trans _ (le_max_right _ _)
  apply (mul_le_mul_of_nonneg_left h₃ (Real.sqrt_nonneg _)).trans
  rw [mul_add]
  exact add_le_add h₂ h₁

/-- Apply both error tests and the nodal gradient sum after deriving all
analytic inputs on the original trajectory. Only the scalar window and
a smooth test are still needed to locate and initialize the restart. -/
theorem closed_rates [FiniteDimensional ℝ V] (hT : γ*t (N+2) ≤ 1)
    (pc : ∀ x, ‖x‖ ≤ K*‖J.symm x‖) (hN : 0 < N) (ha : 0 < a)
    (hj : 2 ≤ j) (before : j ≤ cut) (sep : a ≤ t (j-1)) (ht : t j ≤ b)
    (w : Window g γ K R p (tolerance g) ρ C b) (hz : SmoothTest J B Z L u₀ z ρ C) :
    let δ := localLimit g K R p (tolerance g)
    let c := controls g K R δ sp.lower ha
    6*c.b*τ ≤ 1/2 → τ ≤ restartThreshold g c γ (Real.sqrt R) →
    TimeRates J N cut t γ U S u (closedConstants g γ K R δ sp.lower ha) := by
  intro δ c small hτ
  have e := w.early sol init hγ.le hT hz sp hN hj before ht
  let data := analyticInputsOfFlow sol init hγ hT f sp pc ha sep w hz e ht
  have h := hτ.trans (uniform_rates sol init g c).threshold
  have hist (i : ℕ) (hl : j < i) (hi : i ≤ N+2) : Z (err U (u ∘ t) i) ≤ 1 :=
    (continuation sol data hγ hT small h (by omega : j-1 ≤ i) hi).2.2
  have prior := prior_after_continuation sol init hγ f sp e hist
  have hc := separated_time sol sep (by omega : j-1 ≤ cut) sol.last
  let high := gradientInputsOfFlow sol f sp init g ha hc prior
  have hcap := cap_bounds g K R p a δ
  apply time_rates sol data high init hγ hT small hτ f sp.toVelocityEstimates.products hN
  · intro i lo hi
    exact (e.nodal sol init hγ.le sp lo hi).1.trans hcap.2.2.1.1
  · intro i lo hi
    have he : 0 ≤ data.high i := regularity_nonneg sol L p data.stageNonneg
      (hi.trans (before.trans sol.last))
    exact (e.nodal sol init hγ.le sp lo hi).2.trans (mul_le_mul_of_nonneg_right hcap.1.2.1 he)
  · exact sp.grad
  · intro i lo hi
    exact (sp.grad _).trans ((reference_separated sol init f g sp.toVelocityEstimates ha sep
      (by omega : j-1 ≤ i) hi).trans hcap.2.2.2.2)

end CNSAV.Paper
