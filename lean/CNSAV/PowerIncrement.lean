import CNSAV.LocalErrorClosure
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp

/-! Concavity of the graded comparison power, including a zero left endpoint. -/

namespace CNSAV
open scoped BigOperators

/-- The increment of a concave power bounds the right-endpoint
quadrature of its derivative. The earlier node may be zero. -/
theorem graded_power_increment {s t r : ℝ} (hs : 0 ≤ s)
    (ht : 0 < t) (hr : 0 < r) (hr₁ : r ≤ 1) :
    (t-s)*t^(r-1) ≤ (t^r-s^r)/r := by
  have ratio := div_nonneg hs ht.le
  have arg : -1 ≤ s/t-1 := by linarith only [ratio]
  have h := rpow_one_add_le_one_add_mul_self arg hr.le hr₁
  rw [show 1+(s/t-1) = s/t by ring] at h
  have scaled := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg ht.le r)
  rw [Real.div_rpow hs ht.le,div_mul_cancel₀ _ (Real.rpow_pos_of_pos ht r).ne'] at scaled
  have right : (1+r*(s/t-1))*t^r = t^r-r*((t-s)*t^(r-1)) := by
    rw [Real.rpow_sub_one ht.ne']
    field_simp [ht.ne']
    ring
  rw [right] at scaled
  apply (le_div_iff₀ hr).2
  linarith only [scaled]

end CNSAV
