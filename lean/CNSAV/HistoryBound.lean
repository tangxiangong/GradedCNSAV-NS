import CNSAV.PrefixComparison

/-! Application of the singular comparison to two initial values and all three histories of the weighted error recurrence. -/

namespace CNSAV.Paper
open scoped BigOperators

/-- The true node sequence increases between any two partition indices. -/
theorem nodes_mono {N : ℕ} {t : ℕ → ℝ} (inc : ∀ i < N, t i < t (i+1))
    {m n : ℕ} (hm : m ≤ n) (hn : n ≤ N) : t m ≤ t n := by
  induction n, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact (ih (by omega)).trans (inc n (by omega)).le

private theorem history_choice (Z : ℕ → ℝ) (j l : ℕ) (h : j ≤ l) :
    ∃ k ≤ l, max (Z l) (max (Z j) (Z (j-1))) ≤ Z k := by
  rcases le_total (max (Z j) (Z (j-1))) (Z l) with h₁|h₁
  · exact ⟨l,le_rfl,max_le le_rfl h₁⟩
  rw [max_eq_right h₁]
  rcases le_total (Z (j-1)) (Z j) with h₂|h₂
  · exact ⟨j,h,max_le le_rfl h₂⟩
  exact ⟨j-1,by omega,max_le h₂ le_rfl⟩

/-- Control the last energy from the two Euler energies, a cumulative
source estimate, and a local inequality for any common history bound.
The flag distinguishes implicit and past-only histories. -/
theorem history_bound (current : Bool) (t H F : ℕ → ℝ) {n : ℕ} {μ A B : ℝ}
    (hμ : 0 < μ) (h₁ : μ ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ht : ∀ i, 1 ≤ i → i ≤ n+2 → 0 < t i)
    (inc : ∀ i < n+2, t i < t (i+1))
    (small : current = true → ∀ i < n, 4*B*(t (i+3)-t (i+2)) ≤ 1)
    (first : H 1 ≤ 2*A*(t 2)^μ)
    (budget : ∀ i ≤ n, H 2+(∑ j ∈ Finset.range i, F j) ≤ A*((t (i+2))^μ+(t 2)^μ))
    (step : ∀ j < n, ∀ M : ℝ, H (j+1) ≤ M → H (j+2) ≤ M →
      (current = true → H (j+3) ≤ M) →
      H (j+3)-H (j+2) ≤ F j+(t (j+3)-t (j+2))*(μ/(2*t (j+3))+B)*M) :
    H (n+2) ≤ 2*A*(t (n+2))^μ*Real.exp ((if current then 4*B else 2*B)*t (n+2)) := by
  let Z (j : ℕ) := max 0 (if j=0 then max (H 1) (H 2) else H (j+2))
  let last (j : ℕ) := if current then j+1 else j
  let Y (i : ℕ) := max (Z (last (i-1))) (max (Z (i-1)) (Z (i-1-1)))
  let cost (j : ℕ) := (t (j+3)-t (j+2))*(μ/(2*t (j+3))+B)*Y (j+1)
  have hz (j : ℕ) : 0 ≤ Z j := le_max_left _ _
  have hh (j : ℕ) : H (j+2) ≤ Z j := by
    apply le_trans _ (le_max_right _ _)
    by_cases he : j=0
    · simp [he]
    · simp [he]
  have hm (j : ℕ) : H (j+1) ≤ Z (j-1) := by
    cases j with
    | zero => simp [Z]
    | succ j => exact hh j
  have he (j : ℕ) (hj : j < n) : H (j+3)-H (j+2) ≤ F j+cost j := by
    apply step j hj (Y (j+1))
    · exact (hm j).trans ((le_max_right _ _).trans (le_max_right _ _))
    · exact (hh j).trans ((le_max_left _ _).trans (le_max_right _ _))
    · intro h
      unfold Y last
      simp only [h,↓reduceIte,Nat.add_sub_cancel]
      exact (hh (j+1)).trans (le_max_left _ _)
  have pos (j : ℕ) (hj : j ≤ n) := ht (j+2) (by omega) (by omega)
  have hi (i : ℕ) (hu : i ≤ n) : Z i ≤
      A*((t (i+2))^μ+(t 2)^μ)+∑ j ∈ Finset.range i, cost j := by
    have hp := pos i hu
    have hq := pos 0 (by omega)
    have hc : 0 ≤ ∑ j ∈ Finset.range i, cost j := by
      apply Finset.sum_nonneg
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have hv := ht (j+3) (by omega) (by omega)
      have hy : 0 ≤ Y (j+1) := (hz _).trans (le_max_left _ _)
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (inc (j+2) (by omega)).le)
        (by positivity)) hy
    have hsum := Finset.sum_le_sum (s := Finset.range i) fun j hj =>
      he j ((Finset.mem_range.mp hj).trans_le hu)
    rw [Finset.sum_range_sub (fun j => H (j+2)),Finset.sum_add_distrib] at hsum
    have hh' : H (i+2) ≤ A*((t (i+2))^μ+(t 2)^μ)+∑ j ∈ Finset.range i, cost j := by
      linarith only [hsum,budget i hu]
    apply max_le (add_nonneg (mul_nonneg hA
      (add_nonneg (Real.rpow_nonneg hp.le _) (Real.rpow_nonneg hq.le _))) hc)
    split
    · subst i
      apply max_le _ hh'
      exact first.trans ((by ring : 2*A*(t 2)^μ=A*((t (0+2))^μ+(t 2)^μ)).le.trans
        (le_add_of_nonneg_right hc))
    · exact hh'
  refine (hh n).trans (prefix_comparison current (fun j => t (j+2)) Z Y hμ h₁ hA hB pos
    (fun i j hij hj => nodes_mono inc (by omega : i+2 ≤ j+2) (by omega))
    (fun i _ => hz i) ?_ small hi)
  intro j _
  exact history_choice Z j (last j) (by unfold last; split <;> omega)

end CNSAV.Paper
