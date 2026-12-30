import CNSAV.TrialSize

/-! The exact time grid used by the experiments and identification of its maximum step. -/

namespace CNSAV.Experiment
open Set Filter Paper Paper.Partition
open scoped Topology
variable {p τ α d t x y G : ℝ} {i j m n : ℕ}

/-- Experimental time at a node. The regular part is written in
telescoped form with two equal startup steps. -/
noncomputable def time (p : ℝ) (m : ℕ) (τ : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => τ^p
  | i+2 => 2*τ^p+stepFactor p m τ*(abscissa p i^p-1)

/-- The first two steps have the same length. -/
theorem time_two (p τ : ℝ) (m : ℕ) : time p m τ 2=2*τ^p := by
  simp [time,abscissa]

/-- Exact step lengths after the two starts. -/
theorem time_step (p τ : ℝ) (m i : ℕ) :
    time p m τ (i+2+1)-time p m τ (i+2)=stepFactor p m τ*gap p i := by
  rw [show i+2+1=i+1+2 from rfl,time,time,gap]
  ring

namespace Trial
variable (g : Trial p m τ)
include g

/-- The terminal node equals one by the defining root equation. -/
theorem final : time p m τ (m+1+2)=1 := by
  have h := g.total
  unfold duration tailLength at h
  rw [time,stepFactor]
  convert h using 1
  ring

/-- Each step is positive. -/
theorem increasing (i : ℕ) : time p m τ i < time p m τ (i+1) := by
  have ht := g.root.1
  match i with
  | 0 => rw [time,time]; positivity
  | 1 =>
    rw [time,time_two]
    linarith [Real.rpow_pos_of_pos ht p]
  | i+2 =>
    apply sub_pos.mp
    rw [time_step,stepFactor]
    exact mul_pos (div_pos ht (zero_lt_one.trans_le (gap_one g.power m)))
      (zero_lt_one.trans_le (gap_one g.power i))

/-- The last gap realizes the prescribed root, including the
shortest grid with a single interval after the starts. -/
theorem last_step : time p m τ (m+2+1)-time p m τ (m+2)=τ := by
  rw [time_step,stepFactor,div_mul_cancel₀ _ (zero_lt_one.trans_le (gap_one g.power m)).ne']

/-- The root is an upper bound on all computed steps. -/
theorem step_le (hi : i < m+1+2) : time p m τ (i+1)-time p m τ i ≤ τ := by
  have h := Real.rpow_le_self_of_le_one g.root.1.le g.root.2.le (by linarith [g.power] : 1 ≤ p)
  match i with
  | 0 => rw [time,time,sub_zero]; exact h
  | 1 => rw [time_two,time]; linarith
  | i+2 =>
    have hg := zero_lt_one.trans_le (gap_one g.power m)
    rw [time_step,stepFactor]
    exact (mul_le_mul_of_nonneg_left (gap_mono g.power (show i ≤ m by omega))
      (div_pos g.root.1 hg).le).trans_eq (div_mul_cancel₀ _ hg.ne')

/-- The scalar normalization gives exactly the maximum step. -/
theorem maximum : meshStep (m+1) (time p m τ)=τ := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun i hi => g.step_le (Finset.mem_range.mp hi)
  · exact g.last_step.ge.trans (Finset.le_sup' (fun i => time p m τ (i+1)-time p m τ i)
      (Finset.mem_range.mpr (show m+2 < m+1+2 by omega)))

end Trial

end CNSAV.Experiment
