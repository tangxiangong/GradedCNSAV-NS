import CNSAV.PaperData

/-! Summation of the time-weighted midpoint consistency residual on a
power-graded mesh, including both startup steps. -/
namespace CNSAV.Paper
open scoped BigOperators

/-- A startup budget proportional to the first step and regular costs
proportional to `k * (k/t)^4` give the same prefix bound as the velocity
error energy. The costs may be weighted squared stage gradients. -/
theorem midpoint_consistency_sum {N t τ α} (g : Grid N t τ α) (a : ℕ → ℝ) {R : ℝ}
    (hR : 0 ≤ R) (zero : t 0 = 0) (inc : ∀ i < N+2, t i < t (i+1))
    (nonneg : ∀ i, 1 ≤ i → i ≤ N+2 → 0 ≤ a i)
    (start : a 1+a 2 ≤ R*t 1)
    (cost : ∀ j < N, a (j+3) ≤ R*k t (j+3)*(residualSize t j)^2)
    (n : ℕ) (hn₁ : 1 ≤ n) (hn : n ≤ N+2) :
    (∑ i ∈ Finset.range n, a (i+1)) ≤
      (R*g.startGrade^4+R*g.grade^4/(4*α-3))*τ^4*(t n)^(4*α-3) := by
  have ht₁ : 0 < t 1 := by simpa [zero] using inc 0 (by omega)
  have ge_first (i : ℕ) (hi₁ : 1 ≤ i) (hi : i ≤ N+2) : t 1 ≤ t i := by
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases h : i = 0
      · simp [h]
      · exact (ih (by omega) (by omega)).trans (inc i (by omega)).le
  have time_pos (i : ℕ) (hi₁ : 1 ≤ i) (hi : i ≤ N+2) : 0 < t i :=
    ht₁.trans_le (ge_first i hi₁ hi)
  have hs : a 1+a 2 ≤ (R*g.startGrade^4)*τ^4*(t n)^(4*α-3) :=
    local_error_startup_budget ht₁ (ge_first n hn₁ hn) g.alphaLower.le hR
      (g.startupGrade 1 (by omega) (by omega)) start
  have hr : 0 < 4*α-3 := by linarith only [g.alphaLower]
  have tail_nonneg : 0 ≤ (R*g.grade^4/(4*α-3))*τ^4*(t n)^(4*α-3) := by
    have ht := time_pos n hn₁ hn
    positivity
  by_cases first : n = 1
  · subst n
    rw [Finset.sum_range_one]
    have h₂ := nonneg 2 (by omega) (by omega)
    nlinarith only [hs,tail_nonneg,h₂]
  · obtain ⟨m,rfl⟩ : ∃ m, n=m+2 := ⟨n-2,by omega⟩
    have hm : m ≤ N := by omega
    have regular := graded_residual_sum m t (fun j => a (j+3))
      g.alphaLower g.alphaUpper.le hR
      (fun j hj => ⟨(time_pos (j+2) (by omega) (by omega)).le,
        (inc (j+2) (by omega)).le,time_pos (j+3) (by omega) (by omega)⟩)
      (fun j hj => by
        have h := g.regularGrade j (by omega)
        simpa only [k,show j+3-1 = j+2 by omega] using h)
      (fun j hj => by
        have h := cost j (by omega)
        have sq : (((t (j+3)-t (j+2))/t (j+3))^2)^2 =
            ((t (j+3)-t (j+2))/t (j+3))^4 := by ring
        simpa only [residualSize,k,show j+3-1 = j+2 by omega,sq] using h)
    have regular' : (∑ i ∈ Finset.range m, a (i+3)) ≤
        (R*g.grade^4/(4*α-3))*τ^4*(t (m+2))^(4*α-3) :=
      regular.trans (mul_le_mul_of_nonneg_left
        (sub_le_self _ (Real.rpow_nonneg (time_pos 2 (by omega) (by omega)).le _)) (by positivity))
    have sum_split : (∑ i ∈ Finset.range (m+2), a (i+1)) =
        a 1+a 2+(∑ i ∈ Finset.range m, a (i+3)) := by
      rw [show m+2=2+m by omega,Finset.sum_range_add]
      simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      omega
    rw [sum_split]
    nlinarith only [hs,regular']

end CNSAV.Paper
