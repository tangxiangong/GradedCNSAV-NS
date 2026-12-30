import CNSAV.TrialSchedule

/-! The index power laws for regular gaps and all positive nodes of the normalized trial mesh. -/

namespace CNSAV.Experiment
open Set Filter Paper Paper.Partition
open scoped Topology
variable {p τ α d t x y G : ℝ} {i j m n : ℕ}

/-- Index comparison valid with either offset appearing in the
time and step formulas. -/
theorem index_bounds (hp : 4 < p) (i : ℕ) :
    (i:ℝ)+3 ≤ p*abscissa p i ∧ abscissa p i ≤ (i:ℝ)+2 := by
  have h : 0 < p := by linarith
  unfold abscissa
  rw [mul_add,mul_div_cancel₀ _ h.ne']
  have hb := div_le_self (Nat.cast_nonneg (α := ℝ) i) (by linarith : 1 ≤ p)
  exact ⟨by linarith,by linarith⟩

/-- Both asymptotic estimates for b_n with explicit coefficients. -/
theorem gap_order (hp : 4 < p) (i : ℕ) :
    ((i:ℝ)+3)^(p-1) ≤ p^(p-1)*gap p i ∧
    gap p i ≤ ((i:ℝ)+3)^(p-1) := by
  have h : 0 < p := by linarith
  have ha := zero_lt_one.trans_le (abscissa_one hp i)
  have hb := zero_lt_one.trans_le (abscissa_one hp (i+1))
  have he : 0 ≤ p-1 := by linarith
  constructor
  · have hh := Real.rpow_le_rpow (by positivity) (index_bounds hp i).1 he
    rw [Real.mul_rpow h.le ha.le] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (gap_bounds hp i).1 (by positivity))
  · apply (gap_bounds hp i).2.trans
    have hh := (index_bounds hp (i+1)).2
    push_cast at hh
    exact Real.rpow_le_rpow hb.le (by linarith) he

namespace Trial
variable (g : Trial p m τ)
include g

/-- Scale of the affine abscissa compared with the normalized
node index, for every node after the first. -/
theorem affine_order (i : ℕ) :
    ((i:ℝ)+2)/(m+3) ≤ p*(τ*abscissa p i) ∧
    τ*abscissa p i ≤ 3*p*(((i:ℝ)+2)/(m+3)) := by
  have hp := g.power
  have ht := g.root.1
  have hx := (index_bounds hp i).1
  have hy := (index_bounds hp i).2
  constructor
  · rw [div_le_iff₀ (by positivity)]
    have h := mul_le_mul_of_nonneg_right g.size.1 (show 0 ≤ (i:ℝ)+2 by positivity)
    have h' := mul_le_mul_of_nonneg_left (show (i:ℝ)+2 ≤ p*abscissa p i by linarith)
      (show 0 ≤ τ*(m+3) by positivity)
    linarith only [h,h']
  · rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right g.size.2.2 (show 0 ≤ (i:ℝ)+2 by positivity),
      mul_le_mul_of_nonneg_left hy (show 0 ≤ τ*(m+3) by positivity)]

/-- Uniform two-sided comparison t_i ≍ (i/N)^p on the whole grid. -/
theorem node_order (i : ℕ) (hi : 1 ≤ i) :
    ((i:ℝ)/(m+3))^p ≤ p^p*factor p*time p m τ i ∧
    time p m τ i ≤ (3*p)^p*factor p*((i:ℝ)/(m+3))^p := by
  have hp := g.power
  have h : 0 < p := by linarith
  have ht := g.root.1
  have hc := (factor_bounds hp).1
  match i with
  | 0 => omega
  | 1 =>
    rw [Nat.cast_one,time]
    constructor
    · have hh := (div_le_iff₀ (by positivity : 0 < (m:ℝ)+3)).mpr g.size.1
      exact (Real.rpow_le_rpow (by positivity) hh h.le).trans (le_mul_of_one_le_left
        (by positivity) (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by linarith) h.le) hc))
    · have hh : τ ≤ 3*p*(1/((m:ℝ)+3)) := by
        rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
        exact g.size.2.2
      have hu := Real.rpow_le_rpow ht.le hh h.le
      rw [Real.mul_rpow (by positivity) (by positivity)] at hu
      exact hu.trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) hc) (by positivity))
  | i+2 =>
    push_cast
    have ha := zero_lt_one.trans_le (abscissa_one hp i)
    have h₁ := Real.rpow_le_rpow (by positivity) (g.affine_order i).1 h.le
    have h₂ := Real.rpow_le_rpow (by positivity) (g.affine_order i).2 h.le
    rw [Real.mul_rpow h.le (by positivity),Real.mul_rpow ht.le ha.le] at h₁
    rw [Real.mul_rpow ht.le ha.le,Real.mul_rpow (by positivity) (by positivity)] at h₂
    constructor
    · rw [mul_assoc]
      exact h₁.trans (mul_le_mul_of_nonneg_left (g.nodes i).2 (by positivity))
    · rw [mul_comm ((3*p)^p),mul_assoc]
      exact (g.nodes i).1.trans (mul_le_mul_of_nonneg_left h₂ (by linarith))

end Trial

end CNSAV.Experiment
