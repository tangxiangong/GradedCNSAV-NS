import CNSAV.TrialNodes

/-! Comparison of the exact time and local step to their respective powers of the affine abscissa. -/

namespace CNSAV.Experiment
open Set Filter Paper Paper.Partition
open scoped Topology
variable {p τ α d t x y G : ℝ} {i j m n : ℕ}

/-- The common comparison coefficient, fixed by the exponent. -/
noncomputable def factor (p : ℝ) := ratioBound p+2

/-- The coefficient dominates one and both individual gap ratios. -/
theorem factor_bounds (hp : 4 < p) :
    1 ≤ factor p ∧ ratioBound p ≤ factor p ∧ (2:ℝ)^(p-1) ≤ factor p := by
  have h := ratio_bounds hp
  unfold factor
  exact ⟨by linarith [h.1,h.2],by linarith,by linarith [h.2]⟩

/-- Power of the affine abscissa at node i+2. -/
noncomputable def nodeScale (p τ : ℝ) (i : ℕ) := τ^p*abscissa p i^p

/-- Power of the affine abscissa for step i+3. -/
noncomputable def stepScale (p τ : ℝ) (i : ℕ) := τ^p*abscissa p i^(p-1)

namespace Trial
variable (g : Trial p m τ)
include g

/-- Uniform comparison with the power of the normalized abscissa,
including i=0 where the power difference vanishes. -/
theorem nodes (i : ℕ) :
    time p m τ (i+2) ≤ factor p*nodeScale p τ i ∧
    nodeScale p τ i ≤ factor p*time p m τ (i+2) := by
  have ht := g.root.1
  have hz : 0 < stepFactor p m τ := div_pos ht (zero_lt_one.trans_le (gap_one g.power m))
  have h₁ : 1 ≤ abscissa p i^p := Real.one_le_rpow (abscissa_one g.power i)
    (by linarith [g.power])
  have h₂ := sub_nonneg.mpr h₁
  have h₃ := (ratio_bounds g.power).1.trans (ratio_bounds g.power).2
  have h₄ := mul_le_mul_of_nonneg_right g.stepFactor_bounds.1 h₂
  have h₅ := mul_le_mul_of_nonneg_right g.stepFactor_bounds.2 h₂
  rw [time,nodeScale,factor]
  constructor
  · linarith only [h₄,mul_nonneg (Real.rpow_nonneg ht.le p) h₂,
      mul_nonneg (zero_le_one.trans h₃) (Real.rpow_nonneg ht.le p)]
  · linarith only [h₅,mul_nonneg hz.le h₂,Real.rpow_nonneg ht.le p,
      mul_nonneg (zero_le_one.trans h₃) (Real.rpow_nonneg ht.le p)]

/-- Two-sided comparison of every regular step to its left-endpoint
power at the same affine abscissa, independently of the length. -/
theorem steps (i : ℕ) :
    time p m τ (i+2+1)-time p m τ (i+2) ≤ factor p^2*stepScale p τ i ∧
    stepScale p τ i ≤ factor p^2*(time p m τ (i+2+1)-time p m τ (i+2)) := by
  have ht := g.root.1
  have ha := zero_lt_one.trans_le (abscissa_one g.power i)
  have hb := zero_lt_one.trans_le (abscissa_one g.power (i+1))
  have hz : 0 < stepFactor p m τ := div_pos ht (zero_lt_one.trans_le (gap_one g.power m))
  obtain ⟨h₁,h₂,h₃⟩ := factor_bounds g.power
  have hc := zero_lt_one.trans_le h₁
  have hq : 0 ≤ p-1 := by linarith [g.power]
  have h₄ := Real.rpow_le_rpow hb.le (abscissa_step g.power i).2 hq
  rw [Real.mul_rpow (by norm_num) ha.le] at h₄
  have h₅ := (gap_bounds g.power i).2.trans (h₄.trans
    (mul_le_mul_of_nonneg_right h₃ (by positivity)))
  rw [time_step,stepScale]
  constructor
  · have ht' := g.stepFactor_bounds.1.trans (mul_le_mul_of_nonneg_right h₂ (by positivity))
    apply (mul_le_mul ht' h₅ (zero_le_one.trans (gap_one g.power i)) (by positivity)).trans_eq
    ring
  · have h := h₂.trans (show factor p ≤ factor p^2 by nlinarith)
    have ht' := g.stepFactor_bounds.2.trans (mul_le_mul_of_nonneg_right h hz.le)
    rw [← mul_assoc]
    exact mul_le_mul ht' (gap_bounds g.power i).1 (by positivity) (by positivity)

end Trial

end CNSAV.Experiment
