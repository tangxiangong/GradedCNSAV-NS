import CNSAV.TrialFormula

/-! Exact crossing criteria using rational bounds on the three powers adjacent to a candidate switch. -/

namespace CNSAV.Experiment
open Set Filter Paper Paper.Partition
open scoped Topology
variable {p τ α d t x y G : ℝ} {i j m n : ℕ}
namespace Trial
variable (g : Trial p m τ)
include g

/-- A candidate at or after the second node that straddles the
physical time threshold is exactly the last predicted index. -/
theorem crossing (hi : i ≤ m+1)
    (h₁ : time p m τ (i+2) ≤ d) (h₂ : d < time p m τ (i+2+1)) :
    lastOseen p m τ d=i+2 := by
  unfold lastOseen cutoff
  apply le_antisymm
  · apply Finset.max'_le
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · omega
    have hd := (Finset.mem_filter.mp hj).2
    by_contra! h
    exact h₂.not_ge ((monotone_nat_of_le_succ fun i => (g.increasing i).le) h |>.trans hd)
  · exact Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),h₁⟩))

/-- A small explicit upper bound on the startup time for both
of the reported 256-step trials. -/
theorem two_starts (hm : m=253) (hp : p ≤ 5) : 2*τ^p ≤ 1/100000 := by
  subst m
  have h := g.size.2.1
  norm_num at h
  have ht : τ ≤ 1/50 := by linarith [g.root.1]
  have hb := Real.rpow_le_rpow_of_exponent_ge g.root.1 g.root.2.le
    (by exact_mod_cast g.power.le : ((4:ℕ):ℝ) ≤ p)
  rw [Real.rpow_natCast] at hb
  linarith only [hb,pow_le_pow_left₀ g.root.1.le ht 4]

/-- Certify the crossing using only enclosures of the two local
powers, the final power and an upper bound on the startup duration. -/
theorem enclose (hi : i ≤ m+1) (hd : d ≤ 1) (ht : 2*τ^p ≤ t)
    (h₁ : abscissa p i^p-1 ≤ (d-t)*(abscissa p (m+1)^p-1))
    (h₂ : d*(abscissa p (m+1)^p-1) < abscissa p (i+1)^p-1) :
    lastOseen p m τ d=i+2 := by
  have ha := sub_pos.mpr (terminal_power g.power m)
  have hh := g.remaining.2
  have h₀ := Real.rpow_pos_of_pos g.root.1 p
  apply g.crossing hi
  · rw [g.formula]
    have hx := sub_nonneg.mpr (Real.one_le_rpow (abscissa_one g.power i)
      (by linarith [g.power] : 0 ≤ p))
    linarith only [(div_le_iff₀ ha).mpr h₁,ht,
      mul_nonneg h₀.le (div_nonneg hx ha.le)]
  · rw [show i+2+1=i+1+2 from rfl,g.formula]
    linarith only [mul_lt_mul_of_pos_left ((lt_div_iff₀ ha).mpr h₂) hh,
      mul_le_mul_of_nonneg_left hd h₀.le]

/-- Default initial interval on the two 256-step meshes. -/
theorem certified (hi : i ≤ m+1) (hm : m=253) (hp : p ≤ 5)
    (h₁ : abscissa p i^p-1 ≤ (1/32-1/100000)*(abscissa p (m+1)^p-1))
    (h₂ : (1/32)*(abscissa p (m+1)^p-1) < abscissa p (i+1)^p-1) :
    lastOseen p m τ (1/32)=i+2 :=
  g.enclose hi (by norm_num) (g.two_starts hm hp) h₁ h₂

end Trial

end CNSAV.Experiment
