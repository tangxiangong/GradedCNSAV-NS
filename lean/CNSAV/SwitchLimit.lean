import CNSAV.TrialFormula

/-! Limit of the fraction of Oseen solves computed from the actual crossing of the prescribed physical time. -/

namespace CNSAV.Experiment
open Set Filter Paper Paper.Partition
open scoped Topology
variable {p τ α d t x y G : ℝ} {i j m n : ℕ}
variable {u : ℕ → ℝ} (g : ∀ m, Trial p m (u m)) (lo : (3:ℝ)/4 < α) (hi : α < 1)
    (hp : p=1/(1-α)) (hd : d ∈ Ioo (0:ℝ) 1)
include g lo hi hp hd

/-- The power of the normalized affine abscissa at the last Oseen
node tends to the prescribed fraction of the time interval. -/
theorem abscissa_limit :
    Tendsto (fun m => (abscissa p (lastOseen p m (u m) d-2)/abscissa p (m+1))^p)
      atTop (𝓝 d) := by
  have hp' := (g 0).power
  have h : 0 < p := by linarith
  have h₀ := last_power_limit hp'
  have h₁ := last_time_limit g lo hi hp hd
  have h₂ := ((trial_limit g).rpow_const (Or.inr h.le)).const_mul (2:ℝ)
  rw [Real.zero_rpow h.ne',mul_zero] at h₂
  have hu := tendsto_const_nhds (x := (1:ℝ)) (f := (atTop : Filter ℕ))
  have hl := h₀.add ((hu.sub h₀).mul ((h₁.sub h₂).div (hu.sub h₂) (by norm_num)))
  rw [sub_zero,sub_zero,div_one,one_mul,zero_add] at hl
  refine hl.congr fun m => ?_
  rw [(g m).reverse,Nat.sub_add_cancel ((g m).indices lo hi hp hd.2).1]
  rfl

/-- The physical switch uses a limiting fraction d^(1/p) of the
m+3 intervals, counting both mandatory predictor starts. -/
theorem cutoff_limit :
    Tendsto (fun m => (lastOseen p m (u m) d : ℝ)/(m+3)) atTop (𝓝 (d^(1/p))) := by
  have hp' := (g 0).power
  have h : 0 < p := by linarith
  have h₁ := (abscissa_limit g lo hi hp hd).rpow_const
    (p := p⁻¹) (Or.inl hd.1.ne')
  have h₀ : Tendsto (fun m : ℕ => 1/((m:ℝ)+3)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => by positivity) ?_
    intro m
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have h₂ := h₀.const_mul (p-2)
  rw [mul_zero] at h₂
  have hl := (h₁.mul (h₂.const_add 1)).sub h₂
  rw [add_zero,mul_one,sub_zero,← one_div] at hl
  refine hl.congr fun m => ?_
  have hJ := ((g m).indices lo hi hp hd.2).1
  have h₃ := index_formula hp' m (lastOseen p m (u m) d-2)
  rw [Nat.sub_add_cancel hJ] at h₃
  have ha := zero_lt_one.trans_le (abscissa_one hp' (lastOseen p m (u m) d-2))
  have hb := zero_lt_one.trans_le (abscissa_one hp' (m+1))
  rw [one_div p,Real.rpow_rpow_inv (div_pos ha hb).le h.ne',← mul_div_assoc,mul_one]
  exact h₃.symm

end CNSAV.Experiment
