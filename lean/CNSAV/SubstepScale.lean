import CNSAV.UniformSubsteps

/-! The attained substep maximum and the auxiliary grading parameter with exact first-step normalization. -/

namespace CNSAV.Paper
open Set Filter Finset Partition
open scoped Topology RealInnerProductSpace

variable {T α A d : ℝ} {N i j n m : ℕ} {t : ℕ → ℝ}
variable {L : ℕ} {g : Schedule T α A}

/-- A subdivision of a schedule still has at least three steps. -/
theorem Schedule.subcount (g : Schedule T α A) (hL : 0 < L) :
    2 < L*(g.N+2) := lt_of_lt_of_le (by have := g.grid.regular; omega : 2 < g.N+2)
      (Nat.le_mul_of_pos_left _ hL)

/-- The maximum interval length of the reference partition is exactly
the original maximum divided by the fixed subdivision count. -/
theorem Schedule.submaximum (g : Schedule T α A) (hL : 0 < L) :
    meshStep (L*(g.N+2)-2) (subTime g.t L)=g.size/L := by
  have h₂ := Nat.sub_add_cancel (g.subcount hL).le
  apply le_antisymm
  · apply Finset.sup'_le
    intro i hi
    have h := Finset.mem_range.mp hi
    rw [h₂,Nat.mul_comm L] at h
    have hn := (Nat.div_lt_iff_lt_mul hL).mpr h
    have eq := subTime_length g.t hL (i/L) (Nat.mod_lt i hL)
    rw [Nat.div_add_mod] at eq
    exact eq.le.trans (div_le_div_of_nonneg_right (g.step hn) (by positivity))
  · obtain ⟨i,hi,eq⟩ := Finset.exists_mem_eq_sup' (s := Finset.range (g.N+2))
      ⟨0,Finset.mem_range.mpr (by omega)⟩ (fun i => g.t (i+1)-g.t i)
    have h := Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hi) hL
    rw [← h₂] at h
    change g.size=g.t (i+1)-g.t i at eq
    rw [eq,← subTime_length g.t hL i hL,Nat.add_zero]
    exact Finset.le_sup' (fun j => subTime g.t L (j+1)-subTime g.t L j)
      (Finset.mem_range.mpr h)

/-- Auxiliary time scale used solely in the reference solve.
It is an upper bound on the attained substep maximum. -/
noncomputable def Schedule.subscale (g : Schedule T α A) (L : ℕ) :=
  g.size/(L:ℝ)^(1-α)

/-- The auxiliary scale is between the two actual maxima. -/
theorem Schedule.subscale_bounds (g : Schedule T α A) (hL : 0 < L) :
    g.size/L ≤ g.subscale L ∧ g.subscale L ≤ g.size := by
  have h : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hs : 0 < g.size := g.grid.grading.tau_pos
  exact ⟨div_le_div_of_nonneg_left hs.le (by positivity)
      (Real.rpow_le_self_of_one_le h (by linarith [g.grid.lo])),
    div_le_self hs.le (Real.one_le_rpow h (sub_nonneg.mpr g.grid.hi.le))⟩

/-- The first substep equals the required power of the auxiliary
scale, with no change of exponent. -/
theorem Schedule.subfirst (g : Schedule T α A) (hL : 0 < L) :
    subTime g.t L 1=(g.subscale L)^(1/(1-α)) := by
  have e := subTime_local g.t hL 0 (show 1 ≤ L from hL)
  simp only [Nat.mul_zero,zero_add,Nat.cast_one,mul_one,g.grid.zero,sub_zero] at e
  have hs : 0 < g.size := g.grid.grading.tau_pos
  rw [e,g.grid.first,subscale,Real.div_rpow hs.le (by positivity),
    ← Real.rpow_mul (Nat.cast_nonneg L),mul_one_div_cancel (sub_pos.mpr g.grid.hi).ne',
    Real.rpow_one]
  rfl

end CNSAV.Paper
