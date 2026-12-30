import CNSAV.GradedPrefix

/-! Closing the graded recurrence at the prescribed terminal
time. Only the final three intervals are fitted, with all comparison
constants bounded by two. -/

namespace CNSAV.Paper
open Set Filter
open scoped Topology RealInnerProductSpace
variable {T α A : ℝ} {m n : ℕ}
variable {τ : ℝ}
namespace Schedule

/-- The two equal bridge steps followed by a final step τ. -/
noncomputable def fitted (T α τ : ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => 0
  | i+1 => if i ≤ n then raw T α τ i else if i=n+1 then (raw T α τ n+T-τ)/2
    else if i=n+2 then T-τ else T

/-- All left-node requirements for a positive-time increment. -/
def GoodStep (T α τ x y : ℝ) :=
  x < y ∧ y-x ≤ τ ∧ y-x ≤ 2*(x/T)^α*τ ∧ (x/T)^α*τ ≤ 2*(y-x)

variable (ht : 0 < T) (hk : 0 < τ) (hl : 0 ≤ α) (hu : α < 1)
include ht hk hl

/-- Each step before the bridge has exactly the nominal length. -/
theorem good_raw (h : raw T α τ m ≤ T) :
    GoodStep T α τ (raw T α τ m) (raw T α τ (m+1)) := by
  refine ⟨raw_increasing ht hk α (Nat.lt_succ_self _),raw_le ht hk hl h,?_⟩
  rw [raw_step]
  have := raw_pos hk α ht m
  have hh : 0 < (raw T α τ m/T)^α*τ := by positivity
  constructor <;> linarith only [hh]

include hu

/-- On the last half of the time interval any step between τ/2
and τ obeys the required equivalence, uniformly in τ. -/
theorem good_tail {x y : ℝ} (hx : T/2 ≤ x) (hx' : x ≤ T)
    (hy : τ/2 ≤ y-x) (hy' : y-x ≤ τ) : GoodStep T α τ x y := by
  have hl₁ : 1/2 ≤ x/T := (le_div_iff₀ ht).mpr (by linarith)
  have hl₂ : 0 < x/T := by linarith
  have hu₁ := (div_le_one ht).mpr hx'
  have hu₂ := Real.rpow_le_one hl₂.le hu₁ hl
  have hl₃ : x/T ≤ (x/T)^α := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hl₂ hu₁ hu.le
  have h₁ := mul_le_mul_of_nonneg_right (hl₁.trans hl₃) hk.le
  have h₂ := mul_le_mul_of_nonneg_right hu₂ hk.le
  exact ⟨by linarith,hy',by linarith only [hy',h₁],by linarith only [hy,h₂]⟩

/-- Verification on all positive left nodes of the completed grid. -/
theorem good_fitted (hf : 6*τ ≤ T) (h₁ : T-3*τ ≤ raw T α τ n) (h₂ : raw T α τ n ≤ T-2*τ)
    (hm : 1 ≤ m) (hm' : m < n+2+2) :
    GoodStep T α τ (fitted T α τ n m) (fitted T α τ n (m+1)) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  by_cases hi : i < n
  · simp only [fitted,if_pos (show i ≤ n by omega),if_pos (show i+1 ≤ n by omega)]
    apply good_raw ht hk hl
    exact ((raw_increasing ht hk α).monotone hi.le).trans (by linarith)
  rcases (show i=n ∨ i=n+1 ∨ i=n+2 by omega) with rfl|rfl|rfl
  all_goals
    simp only [fitted]
    split_ifs <;> try omega
    all_goals apply good_tail ht hk hl hu <;> linarith

omit ht hk hl hu in
/-- The last step fixes the parameter as the actual maximum. -/
theorem fitted_last (T α τ : ℝ) (n : ℕ) :
    fitted T α τ n (n+3+1)-fitted T α τ n (n+3)=τ ∧
    fitted T α τ n (n+2+2)=T := by
  simp only [fitted]
  split_ifs <;> first | omega | exact ⟨by ring,rfl⟩

end Schedule

end CNSAV.Paper
