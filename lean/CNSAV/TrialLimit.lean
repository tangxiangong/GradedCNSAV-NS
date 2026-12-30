import CNSAV.TrialOrders

/-! Refinement of the normalized experiment and convergence of the time of its actual last Oseen node. -/

namespace CNSAV.Experiment
open Set Filter Paper Paper.Partition
open scoped Topology
variable {p τ α d t x y G : ℝ} {i j m n : ℕ}
variable {u : ℕ → ℝ}

/-- The last predicted node including both mandatory starts. -/
noncomputable def lastOseen (p : ℝ) (m : ℕ) (τ d : ℝ) :=
  cutoff (m+1) (time p m τ) d

/-- Every index of the last prediction is at least two and lies
strictly before the final node. -/
theorem Trial.indices (g : Trial p m τ) (lo : (3:ℝ)/4 < α) (hi : α < 1)
    (hp : p=1/(1-α)) (hd : d < 1) :
    2 ≤ lastOseen p m τ d ∧ lastOseen p m τ d < m+1+2 :=
  ⟨((g.partition lo hi hp).cutoff_bounds hd).1,(g.partition lo hi hp).cutoff_lt hd⟩

/-- The power of the final affine abscissa tends to infinity
in reciprocal form. -/
theorem last_power_limit (hp : 4 < p) :
    Tendsto (fun m : ℕ => 1/abscissa p (m+1)^p) atTop (𝓝 0) := by
  have h : 0 < p := by linarith
  have ht := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul p
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht ?_ ?_
  · intro m
    have := zero_lt_one.trans_le (abscissa_one hp (m+1))
    positivity
  · intro m
    have ha := zero_lt_one.trans_le (abscissa_one hp (m+1))
    dsimp only
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
    have he := Real.self_le_rpow_of_one_le (abscissa_one hp (m+1)) (by linarith : 1 ≤ p)
    have hf := (index_bounds hp (m+1)).1
    push_cast at hf
    linarith only [hf,mul_le_mul_of_nonneg_left he h.le]

variable (g : ∀ m, Trial p m (u m))
include g

/-- The experimental maximum step tends to zero. -/
theorem trial_limit : Tendsto u atTop (𝓝 0) := by
  have ht := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul p
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun m => (g m).root.1.le) ?_
  intro m
  dsimp only
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  exact (g m).size.2.1

/-- The last predicted time converges to the prescribed switching
time, even if on coarse levels the minimum of two starts is active. -/
theorem last_time_limit (lo : (3:ℝ)/4 < α) (hi : α < 1) (hp : p=1/(1-α))
    (hd : d ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun m => time p m (u m) (lastOseen p m (u m) d)) atTop (𝓝 d) := by
  have hl := (tendsto_const_nhds (x := d)).sub (trial_limit g)
  rw [sub_zero] at hl
  have h (m) (hm : u m ≤ d/4) :
      d-u m ≤ time p m (u m) (lastOseen p m (u m) d) ∧
      time p m (u m) (lastOseen p m (u m) d) ≤ d := by
    have r := (g m).partition lo hi hp
    rw [(g m).maximum] at r
    obtain ⟨_,h₁,_,h₂,h₃⟩ := r.crossing hd.2 hm
    exact ⟨by unfold lastOseen; linarith only [r.maxStep _ h₁,h₃],h₂⟩
  have hev := (trial_limit g).eventually (ge_mem_nhds
    (by linarith [hd.1] : 0 < d/4))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
    (hev.mono fun m hm => (h m hm).1) (hev.mono fun m hm => (h m hm).2)

end CNSAV.Experiment
