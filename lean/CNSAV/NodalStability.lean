import CNSAV.PaperTheorem

/-! The nodal gradient estimate for the numerical velocity is obtained
before the order-two gradient error estimate. It uses the initial
high-norm bound and the continuation of the strong error norm. -/
namespace CNSAV.Paper
open scoped BigOperators

/-- Weighted nodal stability from the small-time energy, the spatial
interpolation inequality, and the regular reference solution at positive
times. The two contributions in the conclusion have one common constant. -/
theorem nodal_stability {H V : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [FiniteDimensional ℝ V]
    {N cut j : ℕ} {t : ℕ → ℝ} {τ α γ : ℝ} {u₀ : V}
    {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {U P ref M F : ℕ → V}
    {S : ℕ → ℝ} {g : Grid N t τ α} {c : Controls}
    (sol : WeightedTrajectory (N+2) cut t 1 γ u₀ J B U P S)
    (data : AnalyticInputs J B g c cut j u₀ U ref M F P S γ)
    (hγ : 0 < γ) (hT : γ*t (N+2) ≤ 1)
    (small : 6*c.b*τ ≤ 1/2) (hτ : τ ≤ restartThreshold g c γ u₀)
    (early : ∀ i, 1 ≤ i → i ≤ j → data.high i+
      ∑ n ∈ Finset.range i, k t (n+1)*‖J.symm (U (n+1))‖^2 ≤ c.R)
    (earlyGradient : ∀ i, 1 ≤ i → i ≤ j → t i*‖J.symm (U i)‖^2 ≤ c.R*data.high i)
    (embedding : ∀ v, ‖J.symm v‖ ≤ data.strong v)
    (regular : ∀ i, j < i → i ≤ N+2 → ‖J.symm (ref i)‖ ≤ c.R) :
    ∀ m, 1 ≤ m → m ≤ N+2 →
      t m*‖J.symm (U m)‖^2+
      ∑ n ∈ Finset.range (N+2), k t (n+1)*‖J.symm (U (n+1))‖^2 ≤
      c.R^2+c.R+2*t (N+2)*(1+c.R)^2 := by
  have hj := data.restart
  have hN := data.before.trans sol.last
  have highNonneg : 0 ≤ data.high j :=
    regularity_nonneg sol data.L c.p data.stageNonneg hN
  have hR := zero_le_one.trans c.one
  have ht := sol.time_nonneg (le_refl (N+2))
  let cost := fun n => k t (n+1)*‖J.symm (U (n+1))‖^2
  have hcost (n : ℕ) (hn : n < N+2) : 0 ≤ cost n :=
    mul_nonneg (sub_nonneg.mpr (sol.inc n hn).le) (sq_nonneg _)
  have post (i : ℕ) (hi : j < i) (hin : i ≤ N+2) : ‖J.symm (U i)‖^2 ≤ (1+c.R)^2 := by
    have h := (embedding (err U ref i)).trans
      (continuation sol data hγ hT small hτ (by omega) hin).2.2
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [show U i=err U ref i+ref i by unfold err; abel,map_add]
    exact (norm_add_le _ _).trans (add_le_add h (regular i hi hin))
  have total (i : ℕ) (hi : j ≤ i) (hin : i ≤ N+2) :
      (∑ n ∈ Finset.range i, cost n) ≤ c.R+t i*(1+c.R)^2 := by
    induction i, hi using Nat.le_induction with
    | base =>
      have h := early j (by omega) le_rfl
      exact ((le_add_of_nonneg_left highNonneg).trans h).trans
        (le_add_of_nonneg_right (mul_nonneg (sol.time_nonneg hN) (sq_nonneg _)))
    | succ i lo ih =>
      have h := mul_le_mul_of_nonneg_left (post (i+1) (by omega) hin)
        (sub_nonneg.mpr (sol.inc i hin).le)
      change cost i ≤ (t (i+1)-t i)*(1+c.R)^2 at h
      rw [Finset.sum_range_succ]
      linarith only [h,ih (by omega)]
  intro m hm hn
  have weighted : t m*‖J.symm (U m)‖^2 ≤ c.R^2+t (N+2)*(1+c.R)^2 := by
    rcases le_or_gt m j with h | h
    · have h₀ : 0 ≤ ∑ n ∈ Finset.range m, cost n := Finset.sum_nonneg
        (fun i hi => hcost i ((Finset.mem_range.mp hi).trans_le hn))
      have hm' := (le_add_of_nonneg_right h₀).trans (early m hm h)
      have hu := (earlyGradient m hm h).trans (mul_le_mul_of_nonneg_left hm' hR)
      linarith only [hu,mul_nonneg ht (sq_nonneg (1+c.R))]
    · exact (mul_le_mul (nodes_mono sol.inc hn le_rfl) (post m h hn) (sq_nonneg _) ht).trans
        (le_add_of_nonneg_left (sq_nonneg _))
  exact (add_le_add weighted (total (N+2) hN le_rfl)).trans_eq (by ring)

end CNSAV.Paper
