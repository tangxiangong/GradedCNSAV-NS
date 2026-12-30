import CNSAV.TrialLimit

/-! Exact positions of the experimental time nodes and their inverse parametrization. -/

namespace CNSAV.Experiment
open Set Filter Paper Paper.Partition
open scoped Topology
variable {p τ α d t x y G : ℝ} {i j m n : ℕ}

/-- The terminal affine power is strictly larger than one, so all
normalizations in the closed formula have nonzero denominators. -/
theorem terminal_power (hp : 4 < p) (m : ℕ) : 1 < abscissa p (m+1)^p := by
  have h : 0 < p := by linarith
  have h₁ : 1 < abscissa p (m+1) := lt_add_of_pos_right _ (by positivity)
  exact Real.one_lt_rpow h₁ h

namespace Trial
variable (g : Trial p m τ)
include g

/-- Total time following the two starts in terms of the last gap. -/
theorem remaining :
    1-2*τ^p=stepFactor p m τ*(abscissa p (m+1)^p-1) ∧ 0 < 1-2*τ^p := by
  have he := g.final
  rw [time] at he
  have hh : 1-2*τ^p=stepFactor p m τ*(abscissa p (m+1)^p-1) := by linarith only [he]
  rw [hh]
  exact ⟨rfl,mul_pos (div_pos g.root.1 (zero_lt_one.trans_le (gap_one g.power m)))
    (sub_pos.mpr (terminal_power g.power m))⟩

/-- Summation of the regular steps after normalization. -/
theorem formula (i : ℕ) :
    time p m τ (i+2)=2*τ^p+(1-2*τ^p)*((abscissa p i^p-1)/(abscissa p (m+1)^p-1)) := by
  have hn := (sub_pos.mpr (terminal_power g.power m)).ne'
  rw [time,g.remaining.1]
  field_simp

/-- Recover the normalized affine abscissa to power p from an
actual node time, with the two starts kept in the formula. -/
theorem reverse (i : ℕ) :
    (abscissa p i/abscissa p (m+1))^p=1/abscissa p (m+1)^p+
      (1-1/abscissa p (m+1)^p)*((time p m τ (i+2)-2*τ^p)/(1-2*τ^p)) := by
  have ht := g.remaining.2.ne'
  have hn := (sub_pos.mpr (terminal_power g.power m)).ne'
  have hp := (zero_lt_one.trans (terminal_power g.power m)).ne'
  have ha := zero_le_one.trans (abscissa_one g.power i)
  have hb := zero_le_one.trans (abscissa_one g.power (m+1))
  rw [Real.div_rpow ha hb,g.formula,add_sub_cancel_left]
  field_simp
  ring

end Trial

/-- The additive index offset in the empirical formula contributes
a correction of order 1/N. -/
theorem index_formula (hp : 4 < p) (m i : ℕ) :
    (((i+2 : ℕ) : ℝ)/(m+3))=
      (abscissa p i/abscissa p (m+1))*(1+(p-2)/(m+3))-(p-2)/(m+3) := by
  have h : 0 < p := by linarith
  have ha := zero_lt_one.trans_le (abscissa_one hp (m+1))
  push_cast
  field_simp
  unfold abscissa
  push_cast
  field_simp
  ring

end CNSAV.Experiment
