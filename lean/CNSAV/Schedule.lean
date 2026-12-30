import CNSAV.TimeTheorem

/-! The temporal grids in the diagonal counterexample. The
parameter is by definition the greatest actual step of the grid. -/

namespace CNSAV.Paper
open Set Filter
open scoped Topology RealInnerProductSpace
variable {T α A : ℝ} {m n : ℕ}

/-- An admissible temporal partition with the same upper and
lower grading constants across a family. -/
structure Schedule (T α A : ℝ) where
  /-- Number of steps following the two backward Euler starts. -/
  N : ℕ
  /-- Nodes indexed from the initial value at zero. -/
  t : ℕ → ℝ
  /-- All original grading conditions including the exact first step. -/
  grid : Partition N t (meshStep N t) α A T

namespace Schedule
variable (g : Schedule T α A)

/-- The maximum step, with no adjustment of the normalization. -/
noncomputable def size (g : Schedule T α A) := meshStep g.N g.t

/-- Positive first step. -/
theorem first (g : Schedule T α A) : 0 < g.t 1 :=
  g.grid.grading.time_pos le_rfl (by omega)

/-- Upper bound for all computed times. -/
theorem top (hn : n ≤ g.N+2) : g.t n ≤ T :=
  (nodes_mono g.grid.inc hn le_rfl).trans_eq g.grid.final

/-- Actual time increments are bounded by the grade parameter. -/
theorem step (hn : n < g.N+2) : g.t (n+1)-g.t n ≤ g.size := g.grid.maxStep n hn

/-- Positivity of the minimum exact scalar. -/
theorem floor_pos (T : ℝ) : 0 < exactSAV (1/T) T := Real.exp_pos _

/-- The minimum exact scalar is at most one. -/
theorem floor_le (T : ℝ) (ht : 0 < T) : exactSAV (1/T) T ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) ht.le)

/-- Bound on all exponential weights by the reciprocal terminal
scalar, with the two Euler evaluations included. -/
theorem beta_bound (hn : n < g.N+2) :
    beta (1/T) g.t n*exactSAV (1/T) T ≤ 1 := by
  rw [beta,exactSAV,← Real.exp_add,Real.exp_le_one_iff,neg_mul,← sub_eq_add_neg,← mul_sub]
  apply mul_nonpos_of_nonneg_of_nonpos (by have := g.grid.final_pos; positivity)
  apply sub_nonpos.mpr
  split
  · exact g.top hn
  linarith only [g.top hn,g.top hn.le]

end Schedule

end CNSAV.Paper
