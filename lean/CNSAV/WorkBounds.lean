import CNSAV.Schedule

/-! Extrema of the actual step lengths and two-sided estimates for the number of steps. -/

namespace CNSAV.Paper
open Set Filter
open scoped Topology RealInnerProductSpace
variable {T α A : ℝ} {m n : ℕ}
open MeasureTheory
namespace Schedule
variable (g : Schedule T α A) {a D x r : ℝ} {i : ℕ}

/-- The shortest actual increment. -/
noncomputable def shortest (g : Schedule T α A) :=
  (Finset.range (g.N+2)).inf' ⟨0,Finset.mem_range.mpr (by omega)⟩
    (fun n => g.t (n+1)-g.t n)

/-- A step is positive and bounded above by the mesh maximum. -/
theorem increment (hi : 1 ≤ i) (hi' : i ≤ g.N+2) :
    0 < k g.t i ∧ k g.t i ≤ g.size := by
  rcases i with _|n
  · omega
  rw [k,Nat.add_sub_cancel]
  exact ⟨sub_pos.mpr (g.grid.inc n hi'),g.step hi'⟩

/-- The step-count bound using the smallest step holds for the
actual minimum even when the lengths are nonmonotone. -/
theorem minimum_count : 0 < g.shortest ∧ ((g.N+2 : ℕ):ℝ) ≤ T/g.shortest := by
  have h : 0 < g.shortest := (Finset.lt_inf'_iff _).mpr fun n hn =>
    sub_pos.mpr (g.grid.inc n (Finset.mem_range.mp hn))
  refine ⟨h,(le_div_iff₀ h).mpr ?_⟩
  have hh := Finset.sum_le_sum (s := Finset.range (g.N+2))
    (fun n hn => show g.shortest ≤ g.t (n+1)-g.t n from
      Finset.inf'_le (fun i => g.t (i+1)-g.t i) hn)
  rwa [Finset.sum_range_sub,g.grid.zero,g.grid.final,sub_zero,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul] at hh

/-- Two-sided comparison of work with terminal time divided by
the maximum step, uniform in the choice of partition. -/
theorem maximum_count :
    T/g.size ≤ ((g.N+2 : ℕ):ℝ) ∧ ((g.N+2 : ℕ):ℝ) ≤
      (Grading.factor (Partition.normalize A T α) α/T^α/(1-α))*(T/g.size) := by
  have ht := g.grid.final_pos
  have hu : 0 < g.size := g.grid.grading.tau_pos
  have h := g.grid.grading.count
  rw [g.grid.final,Real.rpow_sub ht,Real.rpow_one] at h
  refine ⟨(div_le_iff₀ hu).mpr h.1,?_⟩
  rw [← mul_div_assoc,le_div_iff₀ hu]
  exact h.2.trans_eq (by ring)

end Schedule

end CNSAV.Paper
