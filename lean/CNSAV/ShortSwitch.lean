import CNSAV.TrialCrossing
import CNSAV.SwitchLimit

/-! The short prediction experiment, including the two mandatory starts when the first node is already late. -/

namespace CNSAV.Experiment
open Set Filter Paper Paper.Partition
open scoped Topology
variable {p τ α d t x y G : ℝ} {i j m n : ℕ}

/-- For 64 steps the chosen physical threshold precedes even the first
node. The method still executes both predictor starts. -/
theorem short_64 (g : Trial 5 61 τ) :
    (1:ℝ)/2^20 < time 5 61 τ 1 ∧ lastOseen 5 61 τ (1/2^20)=2 := by
  have h : 1/15 < τ := by
    by_contra! h
    have hu : duration 5 61 (1/15) < 1 := by
      norm_num [duration,tailLength,gap,abscissa,show (5:ℝ)=((5:ℕ):ℝ) by norm_num,
        Real.rpow_natCast]
    exact hu.not_ge (g.total.ge.trans
      ((duration_strict g.power 61).monotoneOn g.root.1.le
        (by norm_num : (1:ℝ)/15 ∈ Ici 0) h))
  have ht : (1:ℝ)/2^20 < time 5 61 τ 1 := by
    rw [time,show (5:ℝ)=((5:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    exact lt_trans (by norm_num) (pow_lt_pow_left₀ h (by norm_num) (by decide : 5 ≠ 0))
  refine ⟨ht,?_⟩
  unfold lastOseen cutoff
  apply le_antisymm
  · apply Finset.max'_le
    intro j hj
    rcases Finset.mem_insert.mp hj with h|h
    · exact h.le
    by_contra! h'
    exact ht.not_ge ((monotone_nat_of_le_succ fun i => (g.increasing i).le)
      (by omega : 1 ≤ j) |>.trans (Finset.mem_filter.mp h).2)
  · exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)

private theorem start_upper (g : Trial 5 m τ) {c : ℝ} (hc : 0 < c)
    (h : 1 ≤ c*tailLength 5 m) : 2*τ^(5:ℝ) ≤ 2*c^5 := by
  have hh := g.total
  unfold duration at hh
  have h₀ := Real.rpow_pos_of_pos g.root.1 5
  have hp := mul_pos_iff_of_pos_left hc |>.mp (zero_lt_one.trans_le h)
  have ht : τ ≤ c := le_of_mul_le_mul_right (by linarith only [hh,h,h₀]) hp
  rw [show (5:ℝ)=((5:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ g.root.1.le ht 5) (by norm_num)

/-- The last predicted node on the short 128-step grid. -/
theorem short_128 (g : Trial 5 125 τ) : lastOseen 5 125 τ (1/2^20)=5 := by
  apply g.enclose (i := 3) (by decide) (by norm_num)
    (start_upper g (by norm_num : (0:ℝ) < 1/26) _)
  all_goals
    norm_num [tailLength,gap,abscissa,show (5:ℝ)=((5:ℕ):ℝ) by norm_num,Real.rpow_natCast]

/-- The short 256-step experiment recovers the double extrapolation
on the last 243 steps. -/
theorem short_256 (g : Trial 5 253 τ) :
    lastOseen 5 253 τ (1/2^20)=13 ∧ 256-lastOseen 5 253 τ (1/2^20)=243 := by
  suffices h : lastOseen 5 253 τ (1/2^20)=13 from ⟨h,by rw [h]⟩
  apply g.enclose (i := 11) (by decide) (by norm_num)
    (start_upper g (by norm_num : (0:ℝ) < 1/50) _)
  all_goals
    norm_num [tailLength,gap,abscissa,show (5:ℝ)=((5:ℕ):ℝ) by norm_num,Real.rpow_natCast]

/-- The short interval gives exactly the stated limiting fraction. -/
theorem short_limit {u : ℕ → ℝ} (g : ∀ m, Trial 5 m (u m)) :
    Tendsto (fun m => (lastOseen 5 m (u m) (1/2^20) : ℝ)/(m+3)) atTop (𝓝 (1/16)) := by
  have h := cutoff_limit g (α := 4/5) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num : (1:ℝ)/2^20 ∈ Ioo (0:ℝ) 1)
  have he : ((1:ℝ)/2^20)^((1:ℝ)/5)=1/16 := by
    rw [show (1:ℝ)/2^20=(1/16:ℝ)^(5:ℝ) by
      rw [show (5:ℝ)=((5:ℕ):ℝ) by norm_num,Real.rpow_natCast]; norm_num,
      one_div (5:ℝ),Real.rpow_rpow_inv (by norm_num) (by norm_num)]
  rwa [he] at h

end CNSAV.Experiment
