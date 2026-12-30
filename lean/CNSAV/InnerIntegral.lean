import CNSAV.InnerSum

/-! Convergence of the complete-step sums to a fixed physical integral, including the two moving boundary cells. -/

namespace CNSAV.Paper
open Filter Set Partition
open scoped Topology RealInnerProductSpace

variable {T α A s t ε δ C : ℝ} {i j n m : ℕ} {g : Schedule T α A}
    {grids : ℕ → Schedule T α A}
namespace Schedule
open MeasureTheory
variable {F : ℝ → ℝ} {V : ℕ → ℝ} {Y : ℕ → ℕ → ℝ}

/-- Both grid endpoints lie in the physical observation interval. -/
theorem Inner.ends (h : g.Inner s t) :
    g.t (g.ceilNode s) ∈ Icc s t ∧ g.t (cutoff g.N g.t t) ∈ Icc s t := by
  have h₁ := nodes_mono g.grid.inc h.order.le h.right.le
  exact ⟨⟨h.initial.1,h₁.trans h.final.2⟩,⟨h.initial.1.trans h₁,h.final.2⟩⟩

/-- Continuous integral with limits at the first and last retained
nodes. Both endpoints move by at most one maximum step. -/
theorem inner_integral (hst : s < t) (hc : ContinuousOn F (Icc s t))
    (hf : Tendsto (fun i => (grids i).size) atTop (𝓝 0))
    (hi : ∀ᶠ i in atTop, (grids i).Inner s t) :
    Tendsto (fun i => ∫ r in (grids i).t ((grids i).ceilNode s)..
      (grids i).t (cutoff (grids i).N (grids i).t t), F r) atTop (𝓝 (∫ r in s..t, F r)) := by
  have hint : IntervalIntegrable F volume s t :=
    ContinuousOn.intervalIntegrable_of_Icc hst.le hc
  have hp := intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
  rw [uIcc_of_le hst.le] at hp
  obtain ⟨hl,hr⟩ := inner_limits hf hi
  have ha := (hp s (left_mem_Icc.mpr hst.le)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hl,hi.mono fun _ h => h.ends.1⟩)
  have hb := (hp t (right_mem_Icc.mpr hst.le)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hr,hi.mono fun _ h => h.ends.2⟩)
  have h := hb.sub ha
  simp only [intervalIntegral.integral_same,sub_zero,Function.comp_def] at h
  apply h.congr'
  filter_upwards [hi] with i h
  have hj {a : ℝ} (ha : a ∈ Icc s t) : IntervalIntegrable F volume s a :=
    ContinuousOn.intervalIntegrable_of_Icc ha.1 (hc.mono (Icc_subset_Icc_right ha.2))
  exact intervalIntegral.integral_interval_sub_left (hj h.ends.2) (hj h.ends.1)

/-- Uniform consistency on each observed time cell against the
values of the exact function on that cell. -/
def CellLimit (grids : ℕ → Schedule T α A) (s t : ℝ) (Y : ℕ → ℕ → ℝ) (F : ℝ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ n, (grids i).ceilNode s ≤ n →
    n < cutoff (grids i).N (grids i).t t →
      ∀ r ∈ Icc ((grids i).t n) ((grids i).t (n+1)), |Y i n-F r| ≤ ε

/-- The actual weighted sum converges with no temporal shape
constraint beyond the already proved endpoint properties. -/
theorem CellLimit.integral (h : CellLimit grids s t Y F)
    (hst : s < t) (hc : ContinuousOn F (Icc s t))
    (hf : Tendsto (fun i => (grids i).size) atTop (𝓝 0))
    (hi : ∀ᶠ i in atTop, (grids i).Inner s t) :
    Tendsto (fun i => (grids i).innerSum s t (Y i)) atTop (𝓝 (∫ r in s..t, F r)) := by
  have hb := inner_integral hst hc hf hi
  have ht := sub_pos.mpr hst
  have he : Tendsto (fun i => (grids i).innerSum s t (Y i)-
      (∫ r in (grids i).t ((grids i).ceilNode s)..
        (grids i).t (cutoff (grids i).N (grids i).t t), F r)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hδ := div_pos (half_pos hε) ht
    filter_upwards [hi,h _ hδ] with i h₁ h₂
    rw [Real.dist_eq,sub_zero]
    exact (h₁.sum_error hc hδ.le h₂).trans_lt
      ((div_mul_cancel₀ _ ht.ne').trans_lt (half_lt_self hε))
  simpa only [sub_add_cancel,zero_add] using he.add hb

end Schedule

end CNSAV.Paper
