import CNSAV.TrialRoot

/-! Explicit mesh-independent comparisons for the maximum step and the scaling of the power differences. -/

namespace CNSAV.Experiment
open Set Filter Paper Paper.Partition
open scoped Topology
variable {p τ α d t x y G : ℝ} {i j m n : ℕ}

/-- A single constant for comparison of the last gap with the
inverse power of the maximum step. -/
noncomputable def ratioBound (p : ℝ) := (2*p)^(p-1)

/-- This bound also controls the worst ratio of successive affine
points raised to the power p-1. -/
theorem ratio_bounds (hp : 4 < p) : 1 ≤ (2:ℝ)^(p-1) ∧ (2:ℝ)^(p-1) ≤ ratioBound p :=
  ⟨Real.one_le_rpow (by norm_num) (by linarith),
    Real.rpow_le_rpow (by norm_num) (by linarith) (by linarith)⟩

/-- Scale of a regular power difference. -/
noncomputable def stepFactor (p : ℝ) (m : ℕ) (τ : ℝ) := τ/gap p m

namespace Trial
variable (g : Trial p m τ)
include g

/-- The total number of intervals times τ is bounded above and
below independently of m. The sharper estimate also keeps the
actual number of intervals after startup. -/
theorem size :
    1 ≤ τ*((m:ℝ)+3) ∧ τ*((m:ℝ)+1) ≤ p ∧ τ*((m:ℝ)+3) ≤ 3*p := by
  have hp : 0 < p := by linarith [g.power]
  have ht := g.root.1
  have h := g.total
  unfold duration at h
  obtain ⟨h₁,h₂⟩ := tail_bounds g.power m
  have hu : τ*((m:ℝ)+1) ≤ p := by
    apply (div_le_one hp).mp
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left h₁ ht.le).trans
      (by linarith only [h,Real.rpow_nonneg ht.le p])
  exact ⟨by linarith only [h,mul_le_mul_of_nonneg_left h₂ ht.le,
    Real.rpow_le_self_of_le_one ht.le g.root.2.le (show 1 ≤ p by linarith [g.power])],
    hu,by linarith only [hu,g.root.2,g.power]⟩

/-- Last two affine abscissae on the natural τ scale. -/
theorem last :
    1 ≤ 2*p*(τ*abscissa p m) ∧ τ*abscissa p (m+1) ≤ 2 := by
  have hp : 0 < p := by linarith [g.power]
  have ht := g.root.1
  have he (i : ℕ) : p*(τ*abscissa p i)=τ*(p+(i:ℝ)) := by
    unfold abscissa
    field_simp
  have he' := he (m+1)
  rw [Nat.cast_add,Nat.cast_one] at he'
  constructor
  · have h : (m:ℝ)+3 ≤ 2*(p+m) := by linarith [g.power,Nat.cast_nonneg (α := ℝ) m]
    linarith only [g.size.1,he m,mul_le_mul_of_nonneg_left h ht.le]
  · apply le_of_mul_le_mul_left _ hp
    linarith only [he',g.size.2.1,mul_le_mul_of_nonneg_left g.root.2.le hp.le]

/-- The normalization of each power increment is comparable to
the exact startup step, with a bound depending on the power alone. -/
theorem stepFactor_bounds :
    stepFactor p m τ ≤ ratioBound p*τ^p ∧ τ^p ≤ ratioBound p*stepFactor p m τ := by
  have h₀ : 0 < p := by linarith [g.power]
  have ht := g.root.1
  have h₁ := zero_lt_one.trans_le (abscissa_one g.power m)
  have h₂ := zero_lt_one.trans_le (abscissa_one g.power (m+1))
  have hg := zero_lt_one.trans_le (gap_one g.power m)
  have hq : 0 ≤ p-1 := by linarith [g.power]
  have hh : τ^(p-1)*τ=τ^p := by rw [← Real.rpow_add_one ht.ne',sub_add_cancel]
  constructor
  · have h := Real.one_le_rpow g.last.1 hq
    rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow ht.le h₁.le] at h
    have hb := h.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (gap_bounds g.power m).1 (by positivity))
      (by positivity))
    rw [stepFactor,div_le_iff₀ hg,← hh]
    unfold ratioBound
    linarith only [mul_le_mul_of_nonneg_left hb ht.le]
  · have h := Real.rpow_le_rpow (by positivity) g.last.2 hq
    rw [Real.mul_rpow ht.le h₂.le] at h
    have hb := (mul_le_mul_of_nonneg_left (gap_bounds g.power m).2
      (show 0 ≤ τ^(p-1) by positivity)).trans (h.trans (ratio_bounds g.power).2)
    rw [stepFactor,← mul_div_assoc,le_div_iff₀ hg,← hh]
    linarith only [mul_le_mul_of_nonneg_left hb ht.le]

end Trial

end CNSAV.Experiment
