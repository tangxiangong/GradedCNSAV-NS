import CNSAV.HistoryBound

/-! Exact singular coefficient comparison on an arbitrary positive segment, with the two initial indices and the actual running maximum. -/

namespace CNSAV.Paper
open scoped BigOperators
variable {a m n : ℕ} {μ A B τ : ℝ}

/-- Running maximum of the nonempty part of an energy sequence
starting at index a. Before the first index it is zero. -/
noncomputable def historyMaximum (a : ℕ) (z : ℕ → ℝ) (n : ℕ) : ℝ :=
  if h : a ≤ n then (Finset.Icc a n).sup' (Finset.nonempty_Icc.mpr h) z else 0

private theorem maximum_attained (z : ℕ → ℝ) (hn : a ≤ n) :
    ∃ l ∈ Finset.Icc a n, historyMaximum a z n=z l := by
  rw [historyMaximum,dif_pos hn]
  exact Finset.exists_mem_eq_sup' (Finset.nonempty_Icc.mpr hn) z

private theorem shift_sum (a n : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.Ioc (a+1) (a+n), f i)=
    ∑ j ∈ Finset.range n, (if j+1=1 then 0 else f (a+(j+1))) := by
  induction n with
  | zero => simp [Finset.Ioc_eq_empty_of_le]
  | succ n ih =>
    rw [Finset.sum_range_succ,← ih]
    by_cases hn : n=0
    · simp [hn]
    rw [← Nat.add_assoc,Finset.sum_Ioc_succ_top (by omega),if_neg (by omega)]

/-- The comparison lemma of the error analysis, with an arbitrary
start a, the maximum through the current node, and the time-step
restriction only on the bounded part of the coefficient. -/
theorem singular_comparison (t z : ℕ → ℝ) (ha : 1 ≤ a) (hm : a ≤ m)
    (hμ : 0 < μ) (h₁ : μ ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (pos : ∀ i, 1 ≤ i → i ≤ m → 0 < t i)
    (inc : ∀ i < m, t i < t (i+1))
    (step : ∀ i < m, t (i+1)-t i ≤ τ) (small : 4*B*τ ≤ 1)
    (hz : ∀ i, a ≤ i → i ≤ m → 0 ≤ z i)
    (ineq : ∀ n, a ≤ n → n ≤ m → z n ≤ A*(t n)^μ+
      ∑ i ∈ Finset.Ioc (a+1) n,
        (t i-t (i-1))*(μ/(2*t i)+B)*historyMaximum a z i) :
    z m ≤ 2*A*(t m)^μ*Real.exp (4*B*t m) := by
  obtain ⟨N,rfl⟩ := Nat.exists_eq_add_of_le hm
  let Y (i : ℕ) := if i=1 then 0 else historyMaximum a z (a+i)
  have hist (j : ℕ) (hj : j < N) : ∃ l ≤ j+1, Y (j+1) ≤ z (a+l) := by
    by_cases h : j+1=1
    · exact ⟨0,by omega,by simp only [Y,if_pos h]; exact hz _ le_rfl hm⟩
    obtain ⟨l,hl,he⟩ := maximum_attained z (show a ≤ a+(j+1) by omega)
    rw [Finset.mem_Icc] at hl
    refine ⟨l-a,by omega,?_⟩
    rw [show a+(l-a)=l by omega]
    simp only [Y,if_neg h,he,le_refl]
  refine prefix_comparison true (fun i => t (a+i)) (fun i => z (a+i)) Y
    (N := N) hμ h₁ hA hB (fun i hi => pos _ (by omega) (by omega))
    (fun i j hij hj => nodes_mono inc (by omega : a+i ≤ a+j) (by omega))
    (fun i hi => hz _ (by omega) (by omega)) hist ?_ ?_
  · intro _ j hj
    exact (mul_le_mul_of_nonneg_left (step (a+j) (by omega)) (by positivity)).trans small
  intro n hn
  have h := ineq (a+n) (by omega) (by omega)
  rw [shift_sum] at h
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (Real.rpow_nonneg (pos a ha hm).le _)) hA) ?_)
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro j _
  simp only [Y,← Nat.add_assoc,Nat.add_sub_cancel]
  split <;> simp

end CNSAV.Paper
