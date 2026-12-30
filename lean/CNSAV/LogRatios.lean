import CNSAV.TrialNodes

/-! Equality of the logarithmic scalar formulas in the solver and the power gaps of the paper in real arithmetic. -/

namespace CNSAV.Experiment
open Set Filter Paper Paper.Partition
open scoped Topology
variable {p τ α d t x y G : ℝ} {i j m n : ℕ}

/-- The normalized gap at interval i+3, formed using the logarithm
of one minus the reciprocal of its upper affine coordinate times p. -/
noncomputable def increment (p : ℝ) (i : ℕ) :=
  1-Real.exp (p*Real.log (1-1/(p+(i:ℝ)+1)))

/-- Ratio to the final gap as used by the grid generator. Here
m+3 is the total number of time intervals. -/
noncomputable def logRatio (p : ℝ) (m i : ℕ) :=
  Real.exp (p*Real.log (1-((m:ℝ)-i)/(p+m+1)))*increment p i/increment p m

/-- Closed expression used instead of summing m+1 ratios when
evaluating the scalar residual. -/
noncomputable def logSum (p : ℝ) (m : ℕ) :=
  (1-Real.exp (-p*Real.log (1+((m:ℝ)+1)/p)))/increment p m

private theorem log_power (hx : 0 < x) : Real.exp (p*Real.log x)=x^p := by
  rw [Real.rpow_def_of_pos hx,mul_comm]

variable (hp : 4 < p)
include hp

/-- All logarithms are taken at strictly positive arguments.
The resulting increment is exactly the relative power difference. -/
theorem increment_eq (i : ℕ) :
    0 < 1-1/(p+(i:ℝ)+1) ∧ increment p i=gap p i/abscissa p (i+1)^p := by
  have h : 0 < p := by linarith
  have hl := zero_lt_one.trans_le (abscissa_one hp i)
  have hu := zero_lt_one.trans_le (abscissa_one hp (i+1))
  have ha : 1-1/(p+(i:ℝ)+1)=abscissa p i/abscissa p (i+1) := by
    rw [eq_div_iff hu.ne']
    unfold abscissa
    push_cast
    field_simp
    ring
  rw [increment,ha,log_power (div_pos hl hu),Real.div_rpow hl.le hu.le,gap,sub_div,
    div_self (Real.rpow_pos_of_pos hu p).ne']
  exact ⟨div_pos hl hu,rfl⟩

/-- The logarithmic ratio yields the same normalized step on every
regular interval, including the last one. -/
theorem log_ratio (m i : ℕ) :
    0 < 1-((m:ℝ)-i)/(p+m+1) ∧ logRatio p m i=gap p i/gap p m := by
  have h : 0 < p := by linarith
  have hl := zero_lt_one.trans_le (abscissa_one hp (i+1))
  have hu := zero_lt_one.trans_le (abscissa_one hp (m+1))
  have ha : 1-((m:ℝ)-i)/(p+m+1)=abscissa p (i+1)/abscissa p (m+1) := by
    rw [eq_div_iff hu.ne']
    unfold abscissa
    push_cast
    field_simp
    ring
  rw [logRatio,ha,log_power (div_pos hl hu),Real.div_rpow hl.le hu.le,
    (increment_eq hp i).2,(increment_eq hp m).2]
  refine ⟨div_pos hl hu,?_⟩
  have hg := zero_lt_one.trans_le (gap_one hp m)
  field_simp

/-- Telescoping justifies a single evaluation independent of the
number of intervals in each bisection step. -/
theorem log_sum (m : ℕ) :
    logSum p m=tailLength p m ∧
      logSum p m=∑ i ∈ Finset.range (m+1), logRatio p m i := by
  have hu := zero_lt_one.trans_le (abscissa_one hp (m+1))
  have hg := zero_lt_one.trans_le (gap_one hp m)
  have h : logSum p m=tailLength p m := by
    have ha : 1+((m:ℝ)+1)/p=abscissa p (m+1) := by simp [abscissa]
    rw [logSum,ha,log_power hu,Real.rpow_neg hu.le,(increment_eq hp m).2,tailLength]
    field_simp
  refine ⟨h,?_⟩
  rw [h,← tail_sum p]
  exact Finset.sum_congr rfl (fun i _ => (log_ratio hp m i).2.symm)

/-- Cumulative summation of both equal starts and the first i
regular increments gives exactly the closed time formula. -/
theorem accumulated (m i : ℕ) (τ : ℝ) :
    τ^p+τ^p+(∑ j ∈ Finset.range i, τ*logRatio p m j)=time p m τ (i+2) := by
  simp_rw [fun j => (log_ratio hp m j).2]
  rw [← Finset.mul_sum,← Finset.sum_div,sum_gap,time,stepFactor]
  ring

end CNSAV.Experiment
