import CNSAV.TrialCrossing
import CNSAV.SwitchLimit

/-! Certification of the two reported 256-step switching indices in exact real arithmetic. -/

namespace CNSAV.Experiment
open Set Filter Paper Paper.Partition
open scoped Topology
variable {p τ α d t x y G : ℝ} {i j m n : ℕ}

private theorem power_enclosure {a l u : ℝ} (ha : 0 ≤ a) (hl : 0 ≤ l) (hu : 0 ≤ u)
    (h₁ : l^6 ≤ a^25) (h₂ : a^25 ≤ u^6) :
    l ≤ a^((25:ℝ)/6) ∧ a^((25:ℝ)/6) ≤ u := by
  have h : 0 < ((6:ℕ):ℝ) := by norm_num
  rw [show (25:ℝ)/6=((25:ℕ):ℝ)*((6:ℕ):ℝ)⁻¹ by norm_num,Real.rpow_natCast_mul ha]
  rw [Real.le_rpow_inv_iff_of_pos hl (by positivity) h,
    Real.rpow_inv_le_iff_of_pos (by positivity) hu h,Real.rpow_natCast,Real.rpow_natCast]
  exact ⟨h₁,h₂⟩

/-- The power p=5, corresponding to α=0.8. No approximation of the
normalization root is needed to determine the index. -/
theorem reported_five (g : Trial 5 253 τ) :
    lastOseen 5 253 τ (1/32)=126 := by
  apply g.certified (i := 124) (by decide) rfl le_rfl
  all_goals
    simp only [show (5:ℝ)=((5:ℕ):ℝ) by norm_num,Real.rpow_natCast,abscissa]
    norm_num

/-- The power p=25/6, corresponding to α=0.76. Rational brackets
for the three powers are proved by exact sixth-power comparisons. -/
theorem reported_fraction (g : Trial (25/6) 253 τ) :
    lastOseen (25/6) 253 τ (1/32)=110 := by
  have h₁ := power_enclosure (a := 673/25) (l := 909172) (u := 909173)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₂ := power_enclosure (a := 679/25) (l := 943424) (u := 943425)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₃ := power_enclosure (a := 1549/25) (l := 29317765) (u := 29317766)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply g.certified (i := 108) (by decide) rfl (by norm_num)
  · rw [show abscissa (25/6) 108=673/25 by norm_num [abscissa],
      show abscissa (25/6) (253+1)=1549/25 by norm_num [abscissa]]
    linarith only [h₁.2,h₃.1]
  · rw [show abscissa (25/6) (108+1)=679/25 by norm_num [abscissa],
      show abscissa (25/6) (253+1)=1549/25 by norm_num [abscissa]]
    linarith only [h₂.1,h₃.2]

end CNSAV.Experiment
