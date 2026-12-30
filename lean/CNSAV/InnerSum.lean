import CNSAV.InnerLimits

/-! Weighted sums over complete increments with the true time steps and continuous integrands. -/

namespace CNSAV.Paper
open Filter Set Partition
open scoped Topology RealInnerProductSpace

variable {T α A s t ε δ C : ℝ} {i j n m : ℕ} {g : Schedule T α A}
    {grids : ℕ → Schedule T α A}
namespace Schedule
open MeasureTheory
variable {F : ℝ → ℝ} {V : ℕ → ℝ} {Y : ℕ → ℕ → ℝ}

/-- Sum over complete steps, indexed by the left endpoint. -/
noncomputable def innerSum (g : Schedule T α A) (s t : ℝ) (V : ℕ → ℝ) :=
  ∑ i ∈ Finset.Ico (g.ceilNode s) (cutoff g.N g.t t), (g.t (i+1)-g.t i)*V i

/-- Telescopic increment for an arbitrary scalar sequence. -/
theorem sum_increments (V : ℕ → ℝ) (h : m ≤ n) :
    ∑ i ∈ Finset.Ico m n, (V (i+1)-V i)=V n-V m := by
  rw [Finset.sum_Ico_eq_sub _ h,Finset.sum_range_sub,Finset.sum_range_sub]
  ring

/-- If the value on each increment is within ε of the integrand
throughout that increment, the sum error over the enclosed interval
is at most ε times the interval length. -/
theorem Inner.sum_error (h : g.Inner s t) (hf : ContinuousOn F (Icc s t)) (he : 0 ≤ ε)
    (hv : ∀ n, g.ceilNode s ≤ n → n < cutoff g.N g.t t →
      ∀ r ∈ Icc (g.t n) (g.t (n+1)), |V n-F r| ≤ ε) :
    |g.innerSum s t V-(∫ r in (g.t (g.ceilNode s))..(g.t (cutoff g.N g.t t)), F r)| ≤
      ε*(t-s) := by
  let i := g.ceilNode s
  let j := cutoff g.N g.t t
  have hm (n : ℕ) (hn : n ∈ Ico i j) :
      IntervalIntegrable F volume (g.t n) (g.t (n+1)) :=
    ContinuousOn.intervalIntegrable_of_Icc (g.grid.inc _ (hn.2.trans h.right)).le
      (hf.mono (h.interval hn.1 hn.2))
  have eq := intervalIntegral.sum_integral_adjacent_intervals_Ico (a := g.t) h.order.le hm
  rw [innerSum,← eq,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ n ∈ Finset.Ico i j, ε*(g.t (n+1)-g.t n) := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨hl,hr⟩ := Finset.mem_Ico.mp hn
      have ht := (g.grid.inc _ (hr.trans h.right)).le
      have hb : ∀ r ∈ uIoc (g.t n) (g.t (n+1)), ‖V n-F r‖ ≤ ε := by
        rw [uIoc_of_le ht]
        exact fun r h₁ => (Real.norm_eq_abs _).le.trans (hv n hl hr r (Ioc_subset_Icc_self h₁))
      have hu := intervalIntegral.norm_integral_le_of_norm_le_const hb
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hm n ⟨hl,hr⟩),
        intervalIntegral.integral_const,smul_eq_mul,Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr ht)] at hu
      exact hu
    _ ≤ _ := by
      rw [← Finset.mul_sum,sum_increments _ h.order.le]
      exact mul_le_mul_of_nonneg_left (sub_le_sub h.final.2 h.initial.1) he

end Schedule

end CNSAV.Paper
