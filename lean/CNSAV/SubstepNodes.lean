import CNSAV.SubstepScale

/-! Comparison of positive substep times with the right endpoint of the enclosing parent interval, including the first parent. -/

namespace CNSAV.Paper
open Set Filter Finset Partition
open scoped Topology RealInnerProductSpace

variable {T α A d : ℝ} {N i j n m : ℕ} {t : ℕ → ℝ}
variable {L : ℕ} {g : Schedule T α A}

/-- Parent-to-child time ratio valid on every positive child node. -/
noncomputable def subratio (A T α : ℝ) (L : ℕ) :=
  Grading.ratio (normalize A T α)+L

/-- At positive child index i the parent right node is between the
child time and a uniform multiple of it, even in the first interval. -/
theorem Schedule.parent_node (g : Schedule T α A) (hL : 0 < L)
    (lo : 1 ≤ i) (hi : i < L*(g.N+2)) :
    let s := subTime g.t L i
    0 < s ∧ s ≤ g.t (i/L+1) ∧ g.t (i/L+1) ≤ subratio A T α L*s := by
  intro s
  have h := (g.subpartition hL 0).2.1
  have hn : i/L < g.N+2 := (Nat.div_lt_iff_lt_mul hL).mpr (hi.trans_eq (Nat.mul_comm _ _))
  have h₁ : subTime g.t L 1=g.t 1/L := by
    simpa only [Nat.mul_zero,zero_add,Nat.cast_one,mul_one,g.grid.zero,sub_zero]
      using subTime_local g.t hL 0 (show 1 ≤ L from hL)
  have hs : g.t 1/L ≤ s := h₁.ge.trans (nodes_mono h.inc lo hi.le)
  have hp : 0 < s := (div_pos g.first (by positivity : 0 < (L:ℝ))).trans_le hs
  have hl : g.t (i/L) ≤ s := (subTime_node g.t hL _).ge.trans
    (nodes_mono h.inc (Nat.mul_div_le i L) hi.le)
  have hu : i ≤ L*(i/L+1) := by
    rw [Nat.mul_succ]
    have := Nat.div_add_mod i L
    have := Nat.mod_lt i hL
    omega
  refine ⟨hp,(nodes_mono h.inc hu (Nat.mul_le_mul_left _ hn)).trans_eq
    (subTime_node g.t hL _),?_⟩
  have hr : 0 ≤ Grading.ratio (normalize A T α) := by unfold Grading.ratio; positivity
  rcases Nat.eq_zero_or_pos (i/L) with eq|pos
  · rw [eq,zero_add]
    have h₀ := (div_le_iff₀ (by positivity : 0 < (L:ℝ))).mp hs
    rw [mul_comm] at h₀
    exact h₀.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hr) hp.le)
  exact (g.grid.grading.adjacent pos hn).trans (mul_le_mul
    (le_add_of_nonneg_right (Nat.cast_nonneg L))
    hl (g.grid.grading.time_pos pos hn.le).le (by unfold subratio; positivity))

/-- Uniform two-sided grading constant independent of the original
node count, all node positions, and the spatial mesh. -/
noncomputable def subBound (A T α : ℝ) (L : ℕ) :=
  let F := Grading.factor (normalize A T α) α
  max 1 (max (F*(subratio A T α L)^α*T^α) (L*F/T^α))

end CNSAV.Paper
