import CNSAV.Grading

/-! The first-step comparability variant of the mesh estimates, with all comparison constants chosen before the temporal mesh. -/

namespace CNSAV.Paper
open scoped BigOperators
namespace Grading
variable {N : ℕ} {t : ℕ → ℝ} {τ α G C : ℝ}

/-- Convert a two-sided comparison of the first interval with the
power of the time scale into the powered inequalities of Grading.
The parameter G already incorporates the final-time normalization. -/
theorem of_comparable
    (zero : t 0=0) (inc : ∀ n < N+2, t n < t (n+1))
    (lo : (3:ℝ)/4 < α) (hi : α < 1) (one : 1 ≤ G) (hc : 1 ≤ C)
    (bound : ∀ n < N+2, t (n+1)-t n ≤ τ)
    (first : t 1 ≤ C*τ^(1/(1-α)) ∧ τ^(1/(1-α)) ≤ C*t 1)
    (upper : ∀ n, 1 ≤ n → n < N+2 → t (n+1)-t n ≤ G*τ*(t n)^α)
    (lower : ∀ n, 1 ≤ n → n < N+2 → τ*(t n)^α ≤ G*(t (n+1)-t n)) :
    Grading N t τ α (max G (C^(1-α))) := by
  have ht := inc 0 (by omega)
  rw [zero] at ht
  have hp := (sub_pos.mpr (inc 0 (by omega))).trans_le (bound 0 (by omega))
  have ha := sub_pos.mpr hi
  have hh := zero_le_one.trans hc
  have hk := Real.rpow_pos_of_pos hp (1/(1-α))
  have hu := Real.rpow_le_rpow ht.le first.1 ha.le
  have hl := Real.rpow_le_rpow hk.le first.2 ha.le
  rw [Real.mul_rpow hh hk.le,first_power hp hi] at hu
  rw [Real.mul_rpow hh ht.le,first_power hp hi] at hl
  refine ⟨zero,inc,lo,hi,one.trans (le_max_left _ _),bound,hu.trans ?_,hl.trans ?_,?_,?_⟩
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) hp.le
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · intro n hn h
    have ht' := ht.trans_le (nodes_mono inc hn h.le)
    exact (upper n hn h).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le) (by positivity))
  · intro n hn h
    exact (lower n hn h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (sub_nonneg.mpr (inc n h).le))

/-- Recover the two-sided first-step comparison from the powered
version, with the explicit comparison constant G to the grading power. -/
theorem comparable (g : Grading N t τ α G) :
    t 1 ≤ G^(1/(1-α))*τ^(1/(1-α)) ∧ τ^(1/(1-α)) ≤ G^(1/(1-α))*t 1 := by
  have ht := g.time_pos (by omega : 1 ≤ 1) (by omega)
  have hg := zero_le_one.trans g.one
  have hτ := g.tau_pos
  have ha := sub_pos.mpr g.hi
  have hr : 0 ≤ 1/(1-α) := by positivity
  have he : ((t 1)^(1-α))^(1/(1-α))=t 1 := by
    rw [← Real.rpow_mul ht.le,mul_one_div_cancel ha.ne',Real.rpow_one]
  have hu := Real.rpow_le_rpow (Real.rpow_nonneg ht.le _) g.startUpper hr
  have hl := Real.rpow_le_rpow hτ.le g.startLower hr
  rw [he,Real.mul_rpow hg hτ.le] at hu
  rw [Real.mul_rpow hg (Real.rpow_nonneg ht.le _),he] at hl
  exact ⟨hu,hl⟩

end Grading

end CNSAV.Paper
