import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Positive-time induction with one interpolation order. At each new time
level the two tests of the numerical solution control the energy and all its
dissipation. The negative and mass error tests supply the error at that same
node. Neither step estimate presupposes control of the new extrapolation. -/

namespace CNSAV.Continuation
open scoped BigOperators

/-- Both nodes needed to restart extrapolation lie later than b/2, even
when the next step crosses the cutoff at b. -/
theorem restart_time_lower {b τ s t u : ℝ} (hτ : τ ≤ b/4)
    (hs : t-s ≤ τ) (ht : u-t ≤ τ) (hb : b < u) : b/2 < s := by
  linarith

/-- Energy at one node plus all the dissipation incurred after node j.
Both quantities are controlled in the same induction. -/
noncomputable def accumulated (M cost : ℕ → ℝ) (j i : ℕ) : ℝ :=
  M i + ∑ n ∈ Finset.Ioc j i, cost n

private theorem accumulated_le (M cost t : ℕ → ℝ) (j n : ℕ) {K : ℝ}
    (hj : j ≤ n) (hK : 0 ≤ K) (ht : t n ≤ t (n+1))
    (hc : ∀ i, j < i → i ≤ n → 0 ≤ cost i)
    (step : M (n+1)+cost (n+1) ≤ M n+K*(t (n+1)-t n)*(M n+M (n-1))) :
    accumulated M cost j (n+1) ≤ accumulated M cost j n +
      K*(t (n+1)-t n)*(accumulated M cost j n + accumulated M cost j (n-1)) := by
  have bound (i : ℕ) (hi : i ≤ n) : M i ≤ accumulated M cost j i := by
    apply le_add_of_nonneg_right
    refine Finset.sum_nonneg fun r hr => ?_
    obtain ⟨hr₀,hr₁⟩ := Finset.mem_Ioc.mp hr
    exact hc r hr₀ (hr₁.trans hi)
  have h := mul_le_mul_of_nonneg_left
    (add_le_add (bound n le_rfl) (bound (n-1) (by omega)))
    (mul_nonneg hK (sub_nonneg.mpr ht))
  unfold accumulated at h ⊢
  rw [Finset.sum_Ioc_succ_top hj]
  linarith only [step,h]

private theorem one_step_exponential {L K u t : ℝ} (hL : 0 ≤ L) :
    L*Real.exp (2*K*t)+K*(u-t)*(L*Real.exp (2*K*t)+L*Real.exp (2*K*t))
      ≤ L*Real.exp (2*K*u) := by
  have h := Real.add_one_le_exp (2*K*(u-t))
  calc
    _ = L*Real.exp (2*K*t)*(2*K*(u-t)+1) := by ring
    _ ≤ L*Real.exp (2*K*t)*Real.exp (2*K*(u-t)) := by gcongr
    _ = L*Real.exp (2*K*u) := by
      rw [mul_assoc, ← Real.exp_add, show 2*K*t+2*K*(u-t)=2*K*u by ring]

/-- The size bound is computed from the two energies, with a uniform
constant B for the semidiscrete solution. -/
noncomputable def interpolationFactor (p C L B M K T : ℝ) : ℝ :=
  C*L^(1-1/p)*(B+Real.sqrt (M*Real.exp (2*K*T)))^(1/p)

private theorem from_two_bounds {p C L B A K T τ t E m y : ℝ}
    (hp : 1 < p) (hC : 0 ≤ C) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hA : 0 ≤ A) (hK : 0 ≤ K) (hτ : 0 ≤ τ) (ht : t ≤ T)
    (hm : 0 ≤ m) (mass : m ≤ L*τ^2) (high : E ≤ A*Real.exp (2*K*t))
    (interp : y ≤ C*m^(1-1/p)*(B+Real.sqrt E)^(1/p)) :
    y ≤ interpolationFactor p C L B A K T * τ^(2*(1-1/p)) := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hr : 0 ≤ 1-1/p := sub_nonneg.mpr ((div_le_one hp₀).mpr hp.le)
  have he : E ≤ A*Real.exp (2*K*T) := high.trans (by gcongr)
  refine interp.trans ?_
  calc
    _ ≤ C*(L*τ^2)^(1-1/p)*(B+Real.sqrt (A*Real.exp (2*K*T)))^(1/p) := by
      gcongr
    _ = _ := by
      rw [Real.mul_rpow hL (sq_nonneg τ),← Real.rpow_natCast τ 2,← Real.rpow_mul hτ]
      norm_num only [Nat.cast_ofNat]
      unfold interpolationFactor
      ring

/-- A computable sufficient upper bound on the maximum time step. -/
noncomputable def threshold (p C L B A K T : ℝ) :=
  (1/(interpolationFactor p C L B A K T+1))^(1/(2*(1-1/p)))

/-- The threshold depends only on p and the analytic constants. For each
partition, the estimates at n+1 are conditional on the size bound only
through n. The conclusion includes a bound for accumulated dissipation. -/
theorem close_at_restart {p C L B A K T : ℝ}
    (hp : 1 < p) (hC : 0 ≤ C) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hA : 0 ≤ A) (hK : 0 ≤ K) :
    let τ₀ := threshold p C L B A K T
    0 < τ₀ ∧ ∀ (t M cost mass size : ℕ → ℝ) (j N : ℕ) (τ : ℝ),
      1 ≤ j → j ≤ N → 0 ≤ τ → τ ≤ τ₀ →
      (∀ i ≤ N, 0 ≤ t i ∧ t i ≤ T) → (∀ i < N, t i ≤ t (i+1)) →
      (∀ i, j < i → i ≤ N → 0 ≤ cost i) →
      (∀ i, j-1 ≤ i → i ≤ j → M i ≤ A ∧ mass i ≤ L*τ^2) →
      (∀ i, j-1 ≤ i → i ≤ N → 0 ≤ mass i ∧
        size i ≤ C*(mass i)^(1-1/p)*(B+Real.sqrt (M i))^(1/p)) →
      (∀ n, j ≤ n → n < N → (∀ i, j-1 ≤ i → i ≤ n → size i ≤ 1) →
        M (n+1)+cost (n+1) ≤ M n+K*(t (n+1)-t n)*(M n+M (n-1)) ∧
        mass (n+1) ≤ L*τ^2) →
      ∀ i, j-1 ≤ i → i ≤ N →
        accumulated M cost j i ≤ A*Real.exp (2*K*t i) ∧
        mass i ≤ L*τ^2 ∧
        size i ≤ interpolationFactor p C L B A K T * τ^(2*(1-1/p)) ∧
        size i ≤ 1 := by
  let σ := 2*(1-1/p)
  let D := interpolationFactor p C L B A K T
  have hD : 0 ≤ D := by unfold D interpolationFactor; positivity
  have hσ : 0 < σ := mul_pos (by norm_num) (sub_pos.mpr ((div_lt_one (by linarith : 0 < p)).2 hp))
  let a := 1/(D+1)
  have ha : 0 < a := by unfold a; positivity
  refine ⟨(show 0 < a^(1/σ) by positivity), ?_⟩
  intro t M cost mass size j N τ hj hN hτ small nodes increasing spent initial interp step
  have hs : D*τ^σ ≤ 1 := by
    change τ ≤ a^(1/σ) at small
    have ht := Real.rpow_le_rpow hτ small hσ.le
    rw [← Real.rpow_mul ha.le,one_div_mul_cancel hσ.ne',Real.rpow_one] at ht
    calc
      _ ≤ D*a := mul_le_mul_of_nonneg_left ht hD
      _ ≤ (D+1)*a := mul_le_mul_of_nonneg_right (by linarith) ha.le
      _ = 1 := by unfold a; rw [mul_one_div,div_self (by positivity)]
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro lo hi
    have both : accumulated M cost j i ≤ A*Real.exp (2*K*t i) ∧ mass i ≤ L*τ^2 := by
      by_cases early : i ≤ j
      · have start := initial i lo early
        have hempty : Finset.Ioc j i = ∅ := Finset.Ioc_eq_empty_of_le early
        have t₀ := (nodes i hi).1
        have hexp : 1 ≤ Real.exp (2*K*t i) := Real.one_le_exp_iff.mpr (by positivity)
        exact ⟨by simpa only [accumulated,hempty,Finset.sum_empty,add_zero] using
          start.1.trans (le_mul_of_one_le_right hA hexp),start.2⟩
      obtain ⟨n,rfl⟩ : ∃ n, i=n+1 := ⟨i-1,by omega⟩
      obtain ⟨hm,hv⟩ := step n (by omega) (by omega)
        (fun k hk hk' => (ih k (by omega) hk (by omega)).2.2.2)
      have budget := accumulated_le M cost t j n (by omega) hK (increasing _ (by omega))
        (fun k hk hk' => spent _ hk (by omega)) hm
      have prev (k : ℕ) (hk : j-1 ≤ k) (hk' : k ≤ n) (time : t k ≤ t n) :
          accumulated M cost j k ≤ A*Real.exp (2*K*t n) :=
        (ih k (by omega) hk (by omega)).1.trans (by gcongr)
      have h₁ := prev n (by omega) le_rfl le_rfl
      have h₂ := prev (n-1) (by omega) (by omega) (by
        simpa only [Nat.sub_add_cancel (show 1 ≤ n by omega)] using increasing (n-1) (by omega))
      have hstep := increasing n (by omega)
      exact ⟨budget.trans ((add_le_add h₁ (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂)
        (mul_nonneg hK (sub_nonneg.mpr hstep)))).trans (one_step_exponential hA)),hv⟩
    have hiM : M i ≤ accumulated M cost j i :=
      le_add_of_nonneg_right (Finset.sum_nonneg fun k hk =>
        spent k (Finset.mem_Ioc.mp hk).1 ((Finset.mem_Ioc.mp hk).2.trans hi))
    have estimate := from_two_bounds hp hC hL hB hA hK hτ (nodes i hi).2
      (interp i lo hi).1 both.2 (hiM.trans both.1) (interp i lo hi).2
    exact ⟨both.1,both.2,estimate,estimate.trans hs⟩

end CNSAV.Continuation
