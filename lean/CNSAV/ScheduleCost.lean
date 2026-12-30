import CNSAV.WorkBounds
import CNSAV.MeshRatios

/-! Solve counts, grid constants and the location of the actual transition to two extrapolated velocities. -/

namespace CNSAV.Paper
open Set Filter
open scoped Topology RealInnerProductSpace
variable {T α A : ℝ} {m n : ℕ}
open MeasureTheory
namespace Schedule
variable (g : Schedule T α A) {a D x r : ℝ} {i : ℕ}
open Partition Finset

/-- Number of Oseen solves specified by the prediction rule. -/
noncomputable def oseenCount (d : ℝ) :=
  ∑ n ∈ range (g.N+2), if n < cutoff g.N g.t d then 1 else (0:ℕ)

/-- Number of right-hand sides for the shifted Stokes solve, using
the Oseen identity in the first part of the partition. -/
noncomputable def stokesCount (d : ℝ) :=
  ∑ n ∈ range (g.N+2), if n < cutoff g.N g.t d then 1 else (2:ℕ)

/-- The number of predicted steps, the linear solve counts and the
uniform work bounds derived from the original grading conditions. -/
structure Work (d : ℝ) : Prop where
  /-- Both directions of the interval ratios and the explicit lower
  bound for successive positive time ratios on this actual grid. -/
  ratios : Grading.Ratios g.N g.t g.size α (normalize A T α)
  /-- Both starts are included and the CN tail is nonempty. -/
  switch : let j := cutoff g.N g.t d
    2 ≤ j ∧ j < g.N+2 ∧ (j=2 ∨ g.t j ≤ d) ∧ d < g.t (j+1)
  /-- The Oseen count is the actual cutoff. -/
  oseen : g.oseenCount d=cutoff g.N g.t d
  /-- One Oseen and one Stokes solve, or two Stokes right-hand sides. -/
  total : g.oseenCount d+g.stokesCount d=2*(g.N+2)
  /-- Upper bound from the shortest step. -/
  minimum : 0 < g.shortest ∧ ((g.N+2 : ℕ):ℝ) ≤ T/g.shortest
  /-- Two-sided bound from the maximum step. -/
  maximum : T/g.size ≤ ((g.N+2 : ℕ):ℝ) ∧ ((g.N+2 : ℕ):ℝ) ≤
      (Grading.factor (normalize A T α) α/T^α/(1-α))*(T/g.size)

/-- Exact work and switch location, even for a grid with step two
past the end of the requested physical prediction interval. -/
theorem work {d : ℝ} (hd : d < T) : g.Work d := by
  obtain ⟨hl,ht,ha,hb⟩ := g.grid.cutoff_bounds hd
  refine ⟨g.grid.grading.ratios,⟨hl,g.grid.cutoff_lt hd,ha,hb⟩,?_,?_,g.minimum_count,g.maximum_count⟩
  · have h : (range (g.N+2)).filter (· < cutoff g.N g.t d)=range (cutoff g.N g.t d) := by
      ext i
      simp only [mem_filter,Finset.mem_range]
      exact and_iff_right_of_imp (fun h => h.trans_le ht)
    rw [oseenCount,← sum_filter,h,sum_const,card_range,smul_eq_mul,mul_one]
  · rw [oseenCount,stokesCount,← sum_add_distrib]
    calc
      _ = ∑ _n ∈ range (g.N+2), (2:ℕ) := by
        apply sum_congr rfl
        intro n _
        split <;> rfl
      _ = _ := by rw [sum_const,card_range,smul_eq_mul,mul_comm]

end Schedule

end CNSAV.Paper
