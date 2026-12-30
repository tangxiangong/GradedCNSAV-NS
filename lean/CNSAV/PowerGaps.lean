import CNSAV.Schedule
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The power increments in the experiment, indexed from the third interval. -/

namespace CNSAV.Experiment
open Set Filter Paper Paper.Partition
open scoped Topology
variable {p τ α d t x y G : ℝ} {i j m n : ℕ}

/-- The affine abscissa a_(i+2) with grading power p. -/
noncomputable def abscissa (p : ℝ) (i : ℕ) := 1+(i:ℝ)/p

/-- The increment b_(i+3). -/
noncomputable def gap (p : ℝ) (i : ℕ) := abscissa p (i+1)^p-abscissa p i^p

/-- The grading exponent of the paper gives a power strictly above four. -/
theorem power_gt_four (lo : (3:ℝ)/4 < α) (hi : α < 1) : 4 < 1/(1-α) := by
  rw [lt_div_iff₀ (by linarith : 0 < 1-α)]
  linarith

variable (hp : 4 < p)
include hp

/-- Lower endpoint of the affine progression. -/
theorem abscissa_one (i : ℕ) : 1 ≤ abscissa p i := by
  have : 0 < p := by linarith
  exact le_add_of_nonneg_right (by positivity)

/-- Each affine increment is exactly 1/p. -/
theorem abscissa_step (i : ℕ) :
    abscissa p (i+1)-abscissa p i=1/p ∧ abscissa p (i+1) ≤ 2*abscissa p i := by
  have h : abscissa p (i+1)-abscissa p i=1/p := by simp [abscissa,add_div]
  have hu : 1/p ≤ 1/1 := one_div_le_one_div_of_le zero_lt_one (by linarith)
  exact ⟨h,by linarith [abscissa_one hp i]⟩

/-- Each increment lies between the powers of its two endpoints,
with no asymptotic error or loss in the exponent. -/
theorem gap_bounds (i : ℕ) :
    abscissa p i^(p-1) ≤ gap p i ∧ gap p i ≤ abscissa p (i+1)^(p-1) := by
  have h : 0 < p := by linarith
  have h₀ := abscissa_step hp i
  have h₁ : abscissa p i < abscissa p (i+1) := sub_pos.mp (h₀.1.symm ▸ one_div_pos.mpr h)
  have h₂ : 0 < abscissa p i := zero_lt_one.trans_le (abscissa_one hp _)
  have h₃ : 1 ≤ p := by linarith
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x^p)
    (fun x => p*x^(p-1)) h₁ (Real.continuous_rpow_const (by linarith)).continuousOn
    (fun _ _ => Real.hasDerivAt_rpow_const (Or.inr h₃))
  have hs' : gap p i=s^(p-1) := by
    have hh := (eq_div_iff (sub_pos.mpr h₁).ne').mp he
    rw [h₀.1] at hh
    unfold gap
    exact hh.symm.trans (by field_simp)
  rw [hs']
  exact ⟨Real.rpow_le_rpow h₂.le hs.1.le (by linarith),
    Real.rpow_le_rpow (h₂.trans hs.1).le hs.2.le (by linarith)⟩

/-- All regular increments are positive and at least one. -/
theorem gap_one (i : ℕ) : 1 ≤ gap p i :=
  (Real.one_le_rpow (abscissa_one hp i) (by linarith : 0 ≤ p-1)).trans (gap_bounds hp i).1

/-- The largest regular increment occurs on the final interval. -/
theorem gap_mono : Monotone (gap p) :=
  monotone_nat_of_le_succ fun i => (gap_bounds hp i).2.trans (gap_bounds hp (i+1)).1

omit hp in
/-- Summing the power increments is a single subtraction. -/
theorem sum_gap (p : ℝ) (i : ℕ) :
    ∑ j ∈ Finset.range i, gap p j=abscissa p i^p-1 := by
  unfold gap
  rw [Finset.sum_range_sub (fun j => abscissa p j^p)]
  simp [abscissa]

end CNSAV.Experiment
