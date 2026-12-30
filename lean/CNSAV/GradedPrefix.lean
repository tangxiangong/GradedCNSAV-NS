import CNSAV.Schedule

/-! Existence of partitions with the exact first-step law.
The prefix follows the left-node recurrence until the remaining
time lies between two and three nominal steps. -/

namespace CNSAV.Paper
open Set Filter
open scoped Topology RealInnerProductSpace
variable {T α A : ℝ} {m n : ℕ}
variable {τ : ℝ}
namespace Schedule

/-- An unrestricted positive-node recurrence. Index zero here is
the first positive time of the schedule. -/
noncomputable def raw (T α τ : ℝ) : ℕ → ℝ
  | 0 => τ^(1/(1-α))
  | n+1 => raw T α τ n+(raw T α τ n/T)^α*τ

/-- Exact recurrence for the increments before the last three steps. -/
theorem raw_step (T α τ : ℝ) (n : ℕ) :
    raw T α τ (n+1)-raw T α τ n=(raw T α τ n/T)^α*τ := by
  rw [raw,add_sub_cancel_left]

variable (ht : 0 < T) (hk : 0 < τ)
include hk

/-- Positivity of the exact startup step. -/
theorem raw_pos (α : ℝ) (ht : 0 < T) (n : ℕ) : 0 < raw T α τ n := by
  induction n with
  | zero => rw [raw]; positivity
  | succ n ih => rw [raw]; positivity

/-- When τ≤1 the startup step never exceeds the target maximum. -/
theorem first_le (hk' : τ ≤ 1) (hl : 0 ≤ α) (hu : α < 1) :
    τ^((1:ℝ)/(1-α)) ≤ τ := by
  have hp : 1 ≤ (1:ℝ)/(1-α) :=
    (one_le_div (sub_pos.mpr hu)).mpr (sub_le_self _ hl)
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hk hk' hp

include ht

/-- Strict growth of the raw recurrence. -/
theorem raw_increasing (α : ℝ) : StrictMono (raw T α τ) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h := raw_pos hk α ht n
  rw [raw]
  exact lt_add_of_pos_right _ (by positivity)

/-- The increment is at most τ as long as its left endpoint has
not crossed the given terminal time. -/
theorem raw_le (hl : 0 ≤ α) (hn : raw T α τ n ≤ T) :
    raw T α τ (n+1)-raw T α τ n ≤ τ := by
  have hp := raw_pos hk α ht n
  rw [raw_step]
  exact mul_le_of_le_one_left hk.le (Real.rpow_le_one (by positivity)
    ((div_le_one ht).mpr hn) hl)

/-- Every fixed positive step reaches any prescribed threshold
after finitely many calls to the recurrence. -/
theorem raw_reaches (hl : 0 ≤ α) (b : ℝ) : ∃ n, b ≤ raw T α τ n := by
  let d := (raw T α τ 0/T)^α*τ
  have hp := raw_pos hk α ht 0
  have hd : 0 < d := by unfold d; positivity
  have he (n : ℕ) : n*d ≤ raw T α τ n := by
    induction n with
    | zero => simpa only [Nat.cast_zero,zero_mul] using hp.le
    | succ n ih =>
      have h := (raw_increasing ht hk α).monotone (Nat.zero_le n)
      have hi : d ≤ (raw T α τ n/T)^α*τ :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity)
          (div_le_div_of_nonneg_right h ht.le) hl) hk.le
      rw [Nat.cast_succ,add_mul,one_mul,raw]
      exact add_le_add ih hi
  obtain ⟨n,hn⟩ := exists_nat_gt (b/d)
  exact ⟨n,((div_lt_iff₀ hd).mp hn).le.trans (he n)⟩

/-- Stop the recurrence with room for a final step equal to τ
and two preceding steps between τ/2 and τ. -/
theorem stopping_index (hl : 0 ≤ α) (hu : α < 1) (hk' : τ ≤ 1)
    (hf : 6*τ ≤ T) :
    ∃ n, T-3*τ ≤ raw T α τ n ∧ raw T α τ n ≤ T-2*τ := by
  classical
  have h := raw_reaches ht hk hl (T-3*τ)
  refine ⟨Nat.find h,Nat.find_spec h,?_⟩
  cases he : Nat.find h with
  | zero =>
    rw [raw]
    linarith only [first_le hk hk' hl hu,hf,hk]
  | succ n =>
    have hn := Nat.find_min h (show n < Nat.find h by omega)
    have h₀ : raw T α τ n ≤ T := by linarith only [hn,hk]
    linarith only [hn,raw_le ht hk hl h₀]

end Schedule

end CNSAV.Paper
