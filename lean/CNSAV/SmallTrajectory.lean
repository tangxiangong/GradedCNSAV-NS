import CNSAV.Window

/-! Local bounds on a prefix ending no later than the proof cutoff.
All estimates are proved on the original computed trajectory. -/

namespace CNSAV.Paper
open scoped RealInnerProductSpace BigOperators
open DiscreteInitial

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {N n i j cut : ℕ} {t : ℕ → ℝ} {τ α K R C p γ a b ρ δ ε : ℝ}
    {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {Z : Seminorm ℝ V}
    {L D : V →ₗ[ℝ] V} {u₀ z : V} {u : ℝ → V} {U P : ℕ → V} {S : ℕ → ℝ}

/-- Weighted nodal expenditure on a regular, predicted step. -/
noncomputable def nodalCost (g : Grid N t τ α) (M : ℕ → ℝ) (n : ℕ) :=
  localGain g/2*relStep t n*(M (n+1)+M n)

/-- Uniform numerical estimates up to the last node of the small window. -/
structure Early (g : Grid N t τ α) (L : V →ₗ[ℝ] V) (Z : Seminorm ℝ V)
    (U : ℕ → V) (j cut : ℕ) (p δ ε : ℝ) : Prop where
  /-- Both starts are included. -/
  starts : 2 ≤ j
  /-- Prediction is active on the prefix. -/
  before : j ≤ cut
  /-- All high energies on the prefix are small. -/
  high : ∀ i, 1 ≤ i → i ≤ j → highEnergy L p cut t U i ≤ δ
  /-- All old advecting fields except the first are small with weight. -/
  history : ∀ n, 1 ≤ n → n < j → Real.sqrt (t (n+1))*Z (history t U n) ≤ ε
  /-- Nodal terms retained by summing the local test. -/
  series : ∀ l, l+2 ≤ j →
    ∑ n ∈ Finset.range l, nodalCost g (highEnergy L p cut t U) (n+2) ≤ δ

variable [FiniteDimensional ℝ V] {g : Grid N t τ α}
    (sol : WeightedTrajectory (N+2) cut t 1 γ u₀ J B U P S)
    (init : ‖u₀‖^2 ≤ R) (hγ : 0 ≤ γ) (hT : γ*t (N+2) ≤ 1)
    (w : Window g γ K R p ε ρ C b) (hz : SmoothTest J B Z L u₀ z ρ C)
    (sp : Fractional J B Z L D p K)
include sol init hγ hT w hz

/-- Uniform smallness of the numerical mass distance and of all
stage dissipations, including the backward Euler steps. -/
theorem Window.numerical (hi : i ≤ cut) (ht : t i ≤ b) :
    ‖U i-z‖ ≤ 2*ρ ∧ (∑ n ∈ Finset.range i, stageCost J cut t U n) ≤ ρ^2 := by
  have he := comparison_sum sol init hγ hT g hz hi
  have hc := (w.bounds (sol.time_nonneg (hi.trans sol.last)) ht).2.1
  have hs : 0 ≤ ∑ n ∈ Finset.range i, stageCost J cut t U n :=
    Finset.sum_nonneg (fun n hn => mul_nonneg (sub_nonneg.mpr
      (sol.inc n ((Finset.mem_range.mp hn).trans_le (hi.trans sol.last))).le) (sq_nonneg _))
  refine ⟨?_,by linarith only [he,hc,sq_nonneg ‖U i-z‖]⟩
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) w.pos.le)).mp
  linarith only [he,hc,hs,sq_nonneg ρ]

include sp

/-- Both starts satisfy the high norm budget with the same time window. -/
theorem Window.starts (hn : n < 2) (ht : t (n+1) ≤ b) :
    highEnergy L p cut t U (n+1)+localCost g K R p*ρ^2 ≤ localLimit g K R p ε := by
  have h := w.numerical sol init hγ hT hz (hn.le.trans sol.starts)
    ((sol.inc n (by omega)).le.trans ht)
  have e := euler_start sol init hγ hT g sp hz hn w.absorb (ht.trans w.time)
    (w.bounds (sol.time_nonneg (by omega : n+1 ≤ N+2)) ht).1 h.1
  apply le_trans _ w.budget
  unfold startCost
  linarith only [e]

/-- The complete high norm and weighted history estimate in the proof
window. The induction uses only previously computed norms. -/
theorem Window.early (hN : 0 < N) (lo : 2 ≤ j) (hi : j ≤ cut) (ht : t j ≤ b) :
    Early g L Z U j cut p (localLimit g K R p ε) ε := by
  let M := highEnergy L p cut t U
  let E := fun i => stageCost J cut t U (i-1)
  let r := fun i => relStep t (i-1)
  let A := localCost g K R p
  obtain ⟨ho,hc,hg,_,_⟩ := g.local_constants sp.one ((sq_nonneg _).trans init) (p := p)
  have hj := hi.trans sol.last
  have he : j-2+2=j := by omega
  have htime (i : ℕ) (h : i ≤ j) := (nodes_mono sol.inc h hj).trans ht
  have hm (i : ℕ) (h : i ≤ j) : 0 ≤ M i :=
    high_nonneg _ _ _ _ (sol.time_nonneg (by omega : min i cut ≤ N+2))
  have start := w.starts sol init hγ hT hz sp (by decide : 0 < 2) (htime 1 (by omega))
  have h₁ : M 1 ≤ localLimit g K R p ε :=
    (le_add_of_nonneg_right (mul_nonneg hc.le (sq_nonneg ρ))).trans start
  have h₂ : ∀ l ≤ j-2, M 2+A*(∑ k ∈ Finset.range l, E (k+3)) ≤ localLimit g K R p ε := by
    intro l hl
    have ht' := htime (l+2) (by omega)
    have hd := (w.numerical sol init hγ hT hz (by omega : l+2 ≤ cut) ht').2
    rw [show l+2=2+l by omega,Finset.sum_range_add] at hd
    have hs : 0 ≤ ∑ n ∈ Finset.range 2, stageCost J cut t U n :=
      Finset.sum_nonneg (fun n hn => mul_nonneg
        (sub_nonneg.mpr (sol.inc n (by have := Finset.mem_range.mp hn; omega)).le) (sq_nonneg _))
    have hh : (∑ k ∈ Finset.range l, E (k+3)) ≤ ρ^2 := by
      apply le_trans _ ((le_add_of_nonneg_left hs).trans hd)
      exact Finset.sum_le_sum (fun k _ => le_of_eq (by
        unfold E; rw [show k+3-1=2+k by omega]))
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh hc.le)).trans
      (w.starts sol init hγ hT hz sp (by decide : 1 < 2) (htime 2 lo))
  have hratio (k : ℕ) (hk : k < j-2) : 0 ≤ r (k+3) :=
    div_nonneg (sub_nonneg.mpr (sol.inc (k+2) (by omega)).le)
      (sol.time_nonneg (by omega : k+3 ≤ N+2))
  obtain ⟨high,hist,sum⟩ := (uniform_local_bounds (zero_lt_one.trans sp.lower)
    ho hc hg w.tolerance).2 (j-2) M (oldSize Z t U) E r
    (fun i _ h => hm i (h.trans_eq he)) hratio h₁ h₂
    (fun i h h' prev => local_history sol init hγ g sp hN h (by omega) prev)
    (fun k hk => local_test sol init hγ hT g sp (by omega : 2 ≤ k+2) (by omega))
  refine ⟨lo,hi,fun i h h' => high i h (by omega),?_,?_⟩
  · intro n hn hn'
    have h := hist (n+1) (by omega) (by omega)
    rw [oldSize,Nat.add_sub_cancel] at h
    apply (sq_le_sq₀ (by positivity) w.tolerance.le).mp
    rw [mul_pow,Real.sq_sqrt (sol.time_nonneg (by omega : n+1 ≤ N+2))]
    exact h
  · intro l hl
    exact (le_add_of_nonneg_left (hm (l+2) hl)).trans (sum l (by omega))

end CNSAV.Paper
