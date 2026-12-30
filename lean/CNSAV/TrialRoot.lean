import CNSAV.PowerGaps

/-! Exact existence and uniqueness for the graded step normalization used in the numerical examples. -/

namespace CNSAV.Experiment
open Set Filter Paper Paper.Partition
open scoped Topology
variable {p τ α d t x y G : ℝ} {i j m n : ℕ}

/-- The last normalized gap has index m, so the total number
of intervals is m+3. -/
noncomputable def tailLength (p : ℝ) (m : ℕ) := (abscissa p (m+1)^p-1)/gap p m

/-- The left hand side of the scalar normalization equation. -/
noncomputable def duration (p : ℝ) (m : ℕ) (τ : ℝ) := 2*τ^p+τ*tailLength p m

/-- A normalized trial mesh is determined by its power, length
and positive scalar root. -/
structure Trial (p : ℝ) (m : ℕ) (τ : ℝ) : Prop where
  /-- The auxiliary grading power. -/
  power : 4 < p
  /-- The root is strictly between zero and one. -/
  root : τ ∈ Ioo (0:ℝ) 1
  /-- Normalization to terminal time one. -/
  total : duration p m τ=1

/-- Telescoping the normalized sum exactly, including the case
of a single interval after the two starts. -/
theorem tail_sum (p : ℝ) (m : ℕ) :
    ∑ i ∈ Finset.range (m+1), gap p i/gap p m=tailLength p m := by
  rw [← Finset.sum_div,sum_gap]
  rfl

variable (hp : 4 < p)
include hp

/-- The normalized tail lies between two fixed multiples of
the number of regular intervals. -/
theorem tail_bounds (m : ℕ) :
    ((m:ℝ)+1)/p ≤ tailLength p m ∧ tailLength p m ≤ (m:ℝ)+1 := by
  have hp₀ : 0 < p := by linarith
  have hg := zero_lt_one.trans_le (gap_one hp m)
  constructor
  · let a := abscissa p (m+1)
    have h : 1 ≤ a := abscissa_one hp _
    have hp' := Real.one_le_rpow h (by linarith : 0 ≤ p-1)
    have ha : a-1=((m:ℝ)+1)/p := by simp [a,abscissa]
    have he : a^(p-1)*a=a^p := by
      rw [← Real.rpow_add_one (by linarith : a ≠ 0),sub_add_cancel]
    rw [tailLength,le_div_iff₀ hg,← ha]
    apply (mul_le_mul_of_nonneg_left (gap_bounds hp m).2 (sub_nonneg.mpr h)).trans
    change (a-1)*a^(p-1) ≤ a^p-1
    linarith only [he,hp']
  · rw [← tail_sum p]
    calc
      _ ≤ ∑ _i ∈ Finset.range (m+1), (1:ℝ) := Finset.sum_le_sum fun i hi =>
        (div_le_one hg).mpr (gap_mono hp (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
      _ = _ := by simp

/-- Strict monotonicity on the whole nonnegative half-line. -/
theorem duration_strict (m : ℕ) : StrictMonoOn (duration p m) (Ici 0) := by
  have hp₀ : 0 < p := by linarith
  have ht : 0 ≤ tailLength p m := le_trans (by positivity) (tail_bounds hp m).1
  intro x hx y _ he
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow hx he hp₀) (by norm_num : (0:ℝ) < 2))
    (mul_le_mul_of_nonneg_right he.le ht)

/-- Existence and uniqueness of the exact root used in the
experiment. This is the target of the scalar bisection. -/
theorem trial_unique (m : ℕ) : ∃! τ, Trial p m τ := by
  have hp₀ : 0 < p := by linarith
  have ht : 0 ≤ tailLength p m := le_trans (by positivity) (tail_bounds hp m).1
  have h : Continuous (duration p m) :=
    (continuous_const.mul (Real.continuous_rpow_const hp₀.le)).add
      (continuous_id.mul continuous_const)
  have h₀ : duration p m 0 < 1 := by simp [duration,Real.zero_rpow hp₀.ne']
  have h₁ : 1 < duration p m 1 := by simp only [duration,Real.one_rpow,one_mul]; linarith
  obtain ⟨τ,hτ,e⟩ := intermediate_value_Ioo zero_le_one h.continuousOn ⟨h₀,h₁⟩
  exact ⟨τ,⟨hp,hτ,e⟩,fun y hy => (duration_strict hp m).injOn hy.root.1.le hτ.1.le
    (hy.total.trans e.symm)⟩

end CNSAV.Experiment
