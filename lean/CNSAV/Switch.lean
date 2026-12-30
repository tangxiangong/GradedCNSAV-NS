import CNSAV.Grading
import CNSAV.Solvability

/-! The physical cutoff and the shorter interval used only in the proof.
All the bounds here use the partition of (3.1), including the two mandatory starts. -/

namespace CNSAV.Paper.Partition
open Finset
open scoped RealInnerProductSpace

variable {N : ℕ} {t : ℕ → ℝ} {τ α A T b d : ℝ} (p : Partition N t τ α A T)
include p

/-- The terminal time of the strictly increasing partition is positive. -/
theorem final_pos : 0 < T := p.final ▸ p.grading.time_pos (by omega : 1 ≤ N+2) le_rfl

/-- The switch always leaves a nonempty CN tail, even on coarse partitions. -/
theorem cutoff_lt (hd : d < T) : cutoff N t d < N+2 := by
  obtain ⟨_,top,alt,_⟩ := p.cutoff_bounds hd
  refine lt_of_le_of_ne top ?_
  intro h
  rcases alt with h₂|ht
  · have := p.regular
    omega
  · rw [h,p.final] at ht
    exact hd.not_ge ht

/-- Moving the cutoff to a later time never shortens the prediction interval. -/
theorem nested (hb : b < T) (hbd : b ≤ d) : cutoff N t b ≤ cutoff N t d := by
  have h := p.cutoff_bounds hb
  apply le_max'
  rcases h.2.2.1 with h₂|ht
  · rw [h₂]
    exact mem_insert_self _ _
  · exact mem_insert_of_mem (mem_filter.mpr
      ⟨mem_range.mpr (by have := h.2.1; omega),ht.trans hbd⟩)

/-- For a sufficiently fine grid the proof restart is a genuine crossing.
The older history node is strictly later than half the restart time. -/
theorem crossing (hb : b < T) (fine : τ ≤ b/4) :
    let j := cutoff N t b
    2 ≤ j ∧ j < N+2 ∧ b/2 < t (j-1) ∧ t j ≤ b ∧ b < t (j+1) := by
  intro j
  obtain ⟨lo,_,alt,next⟩ := p.cutoff_bounds hb
  have hi := p.cutoff_lt hb
  have step := p.maxStep (j-1) (by unfold j; omega)
  rw [Nat.sub_add_cancel (by unfold j; omega : 1 ≤ j)] at step
  refine ⟨lo,hi,?_,?_,next⟩
  · change b < t (j+1) at next
    linarith only [p.maxStep j hi,step,next,fine]
  · rcases alt with h|h
    · unfold j
      rw [h]
      have h₁ := p.maxStep 0 (by omega)
      rw [p.zero] at h₁
      linarith only [p.maxStep 1 (by omega),h₁,fine,p.grading.tau_pos]
    · exact h

/-- An index beyond the restart has both history nodes in the separated region. -/
theorem separated_history (hb : b < T) (fine : τ ≤ b/4) {i : ℕ}
    (lo : cutoff N t b ≤ i) (hi : i < N+2) : b/2 < t (i-1) ∧ b/2 < t i := by
  have h := (p.crossing hb fine).2.2.1
  exact ⟨h.trans_le (nodes_mono p.inc (Nat.sub_le_sub_right lo 1) (by omega)),
    h.trans_le (nodes_mono p.inc (by omega) hi.le)⟩

/-- The prescribed exponential damping fits the estimate on the entire partition. -/
theorem damping : 0 < 1/T ∧ (1/T)*t (N+2) = 1 := by
  rw [p.final]
  exact ⟨one_div_pos.mpr p.final_pos,one_div_mul_cancel p.final_pos.ne'⟩

/-- The actual cutoff, time nodes and damping give a solvable scheme for any
mass datum and any skew convection operator. No small-step condition is used. -/
theorem trajectory {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [FiniteDimensional ℝ V] (J : H ≃L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] V)
    (skew : ∀ v w, ⟪B v w,w⟫=0) (u₀ : V) (hd : d < T) :
    ∃ U P S, WeightedTrajectory (N+2) (cutoff N t d) t 1 (1/T) u₀ J B U P S :=
  exists_trajectory J B skew u₀ zero_le_one p.damping.1.le
    (p.cutoff_bounds hd).1 (p.cutoff_lt hd).le p.zero p.inc

end CNSAV.Paper.Partition
