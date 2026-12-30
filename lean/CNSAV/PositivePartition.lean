import CNSAV.Schedule

/-! The physical prediction mask on arbitrary increasing nodes, including uniformly subdivided reference grids. -/

namespace CNSAV.Paper
open Set Filter Finset Partition
open scoped Topology RealInnerProductSpace

variable {T α A d : ℝ} {N i j n m : ℕ} {t : ℕ → ℝ}

/-- Minimal time assumptions for well-posedness and the endpoint
implementation. The upper limit j counts all predicted intervals. -/
structure PositivePartition (N j : ℕ) (t : ℕ → ℝ) : Prop where
  /-- Both backward Euler starts precede the switch. -/
  two : 2 ≤ j
  /-- No index outside the partition is used. -/
  last : j ≤ N
  /-- Initial time. -/
  zero : t 0=0
  /-- Strictly positive spacings. -/
  inc : ∀ n < N, t n < t (n+1)

/-- The literal implementation test, with n the left index. -/
def PredictionMask (N j : ℕ) (t : ℕ → ℝ) (d : ℝ) :=
  ∀ n < N, n < j ↔ n < 2 ∨ t (n+1) ≤ d

/-- Any increasing grid starting at zero with at least two steps
admits the original maximum-index formula. No grading is needed. -/
theorem positive_cutoff (hN : 2 ≤ N) (hz : t 0=0) (hi : ∀ i < N, t i < t (i+1)) (d : ℝ) :
    let j := cutoff (N-2) t d
    PositivePartition N j t ∧ PredictionMask N j t d := by
  intro j
  have hl : 2 ≤ j := le_max' _ _ (mem_insert_self _ _)
  have h : j ∈ window (N-2) t d := max'_mem _ _
  have he : j=2 ∨ (j ≤ N ∧ t j ≤ d) := by
    have h₁ : N-2+3=N+1 := by omega
    simpa only [window,h₁,Finset.mem_insert,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff] using h
  have hu : j ≤ N := by omega
  refine ⟨⟨hl,hu,hz,hi⟩,?_⟩
  intro n hn
  constructor
  · intro hj
    rcases he with h₂|h₂
    · exact Or.inl (hj.trans_eq h₂)
    · exact Or.inr ((nodes_mono hi (show n+1 ≤ j from hj) hu).trans h₂.2)
  · rintro (h₂|h₂)
    · exact h₂.trans_le hl
    · exact le_max' _ (n+1) (mem_insert_of_mem (mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega),h₂⟩))

/-- The same cutoff is used for the graded solve and the direct
per-interval test, including a threshold at a node. -/
theorem Schedule.mask (g : Schedule T α A) (d : ℝ) :
    PositivePartition (g.N+2) (cutoff g.N g.t d) g.t ∧
      PredictionMask (g.N+2) (cutoff g.N g.t d) g.t d := by
  simpa only [Nat.add_sub_cancel] using positive_cutoff
    (by omega : 2 ≤ g.N+2) g.grid.zero g.grid.inc d

namespace PositivePartition
variable (h : PositivePartition N j t)
include h

/-- The stage weights are both strictly positive. -/
theorem weights (hi : i < N) : 0 < velocityWeight j t i ∧ 0 < savWeight i := by
  have h₀ : 0 ≤ t i := by simpa only [h.zero] using nodes_mono h.inc (Nat.zero_le i) hi.le
  obtain ⟨a,b⟩ := weights_bounds j h₀ (h.inc _ hi)
  exact ⟨by linarith only [a.1],by linarith only [b.1]⟩

/-- The time-weighted velocity stage can be evaluated as the
reciprocal of one plus the ratio of consecutive times. -/
theorem weight_ratio (hl : 2 ≤ i) (hi : i < j) :
    velocityWeight j t i=(1+t i/t (i+1))⁻¹ := by
  have hn := hi.trans_le h.last
  have h₀ : 0 ≤ t i := by simpa only [h.zero] using nodes_mono h.inc (Nat.zero_le i) hn.le
  have h₁ := h₀.trans_lt (h.inc _ hn)
  simp only [velocityWeight,if_pos hi,weightedTheta,if_neg (not_lt.mpr hl)]
  rw [show 1+t i/t (i+1)=(t (i+1)+t i)/t (i+1) by rw [add_div,div_self h₁.ne'],inv_div]

end PositivePartition

end CNSAV.Paper
