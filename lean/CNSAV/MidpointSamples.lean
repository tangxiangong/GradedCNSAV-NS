import CNSAV.SubstepGrading
import CNSAV.PositiveInterval

/-! Exact sampling of coarse midpoints and the physical measure of the experimental observation window. -/

namespace CNSAV.Paper
open Set Filter Finset Partition
open scoped Topology RealInnerProductSpace

variable {T α A d : ℝ} {N i j n m : ℕ} {t : ℕ → ℝ}
variable {L : ℕ} {g : Schedule T α A}
variable {a : ℝ}

/-- Index in the subdivision by 2L corresponding to the midpoint of step i. -/
def sampleIndex (L i : ℕ) := 2*L*(i-1)+L

/-- Each midpoint sample is a positive node of the reference solve,
and the preceding increment is exactly the parent step divided by 2L. -/
theorem Schedule.sample (g : Schedule T α A) (hL : 0 < L) (lo : 1 ≤ i)
    (hi : i ≤ g.N+2) :
    let j := sampleIndex L i
    let t := subTime g.t (2*L)
    1 ≤ j ∧ j ≤ 2*L*(g.N+2) ∧ t j=(g.t (i-1)+g.t i)/2 ∧
      k t j=k g.t i/(2*(L:ℝ)) := by
  intro j t
  have hi' : i-1+1=i := Nat.sub_add_cancel lo
  have h₁ : 1 ≤ j := by unfold j sampleIndex; omega
  have h₂ : j ≤ 2*L*(g.N+2) := by
    apply le_trans _ (Nat.mul_le_mul_left (2*L) hi)
    conv_rhs => rw [← hi',Nat.mul_succ]
    unfold j sampleIndex
    omega
  refine ⟨h₁,h₂,?_,?_⟩
  · exact (subTime_middle g.t hL (i-1)).trans (by rw [hi'])
  · have h := subTime_length g.t (by omega : 0 < 2*L) (i-1) (by omega : L-1 < 2*L)
    have he : 2*L*(i-1)+(L-1)=j-1 := by unfold j sampleIndex; omega
    rw [he,Nat.sub_add_cancel h₁,hi',Nat.cast_mul,Nat.cast_ofNat] at h
    exact h

/-- Physical midpoint is separated from zero even on an interval
straddling the left boundary of the observation window. -/
theorem Schedule.middle_lower (g : Schedule T α A) (hi : i ≤ g.N+2)
    (ht : a ≤ g.t i) : a/2 ≤ (g.t (i-1)+g.t i)/2 := by
  have hp := nodes_mono g.grid.inc (Nat.zero_le (i-1)) (by omega)
  rw [g.grid.zero] at hp
  linarith

/-- Exact total overlap weight, including a partially observed
first interval and allowing a=T. -/
theorem Schedule.overlap_sum (g : Schedule T α A) (ha : 0 ≤ a) (ha' : a ≤ T) :
    ∑ i ∈ Finset.Icc 1 (g.N+2), g.overlap a i=T-a := by
  have partialSum (n : ℕ) (hn : n ≤ g.N+2) :
      ∑ i ∈ Finset.Icc 1 n, g.overlap a i=max (g.t n) a-a := by
    induction n with
    | zero => simp [g.grid.zero,max_eq_right ha]
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega),ih (by omega),g.overlap_eq hn,
        Nat.add_sub_cancel]
      have := g.grid.inc n hn
      rcases le_total (g.t (n+1)) a with h|h
      · rw [max_eq_right (this.le.trans h),max_eq_right (sub_nonpos.mpr h),max_eq_right h]
        ring
      rw [max_eq_left h,max_eq_left (sub_nonneg.mpr (max_le this.le h))]
      ring
  rw [partialSum _ le_rfl,g.grid.final,max_eq_left ha']

end CNSAV.Paper
