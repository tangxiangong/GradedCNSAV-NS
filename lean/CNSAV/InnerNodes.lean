import CNSAV.InteriorSpan

/-! The exact set of complete increments of an interior interval, including endpoints which happen to be time nodes. -/

namespace CNSAV.Paper
open Filter Set Partition
open scoped Topology RealInnerProductSpace

variable {T α A s t ε δ C : ℝ} {i j n m : ℕ} {g : Schedule T α A}
    {grids : ℕ → Schedule T α A}

namespace Schedule

/-- Leftmost node of the observation interval, retaining an exact
contact with s. Correct once both starts precede s. -/
noncomputable def ceilNode (g : Schedule T α A) (s : ℝ) :=
  let i := cutoff g.N g.t s
  if g.t i=s then i else i+1

/-- Closed observation interval with enough steps for the momentum
test and one older positive-time node for every extrapolation. -/
structure Inner (g : Schedule T α A) (s t : ℝ) : Prop where
  /-- Both Euler steps precede the selected increments. -/
  starts : 2 ≤ g.ceilNode s
  /-- At least one complete increment is observed. -/
  order : g.ceilNode s < cutoff g.N g.t t
  /-- The right index is reached before the final time. -/
  right : cutoff g.N g.t t < g.N+2
  /-- Even the oldest history time is separated from zero. -/
  previous : s/2 < g.t (g.ceilNode s-1)
  /-- Left endpoint, within one step of s. -/
  initial : g.t (g.ceilNode s) ∈ Icc s (s+g.size)
  /-- Right endpoint, within one step of t. -/
  final : g.t (cutoff g.N g.t t) ∈ Icc (t-g.size) t
  /-- Exact criterion for belonging to the list of complete increments. -/
  cells : ∀ n < g.N+2, s ≤ g.t n ∧ g.t (n+1) ≤ t ↔
    g.ceilNode s ≤ n ∧ n < cutoff g.N g.t t

/-- Once the parent schedule is fine enough, the selected set is
exactly the one used by the interior momentum argument. -/
theorem inner_nodes (g : Schedule T α A) (hs : s < t) (ht : t < T)
    (h₁ : g.size ≤ s/4) (h₂ : 2*g.size < t-s) : g.Inner s t := by
  let i := cutoff g.N g.t s
  let j := cutoff g.N g.t t
  obtain ⟨hi,hi',hp,hl,hr⟩ := g.grid.crossing (hs.trans ht) h₁
  obtain ⟨_,hj,_,hu,hv⟩ := g.grid.crossing ht (by
    change g.size ≤ t/4
    linarith only [hs,h₁])
  have ha : i ≤ g.ceilNode s ∧ g.ceilNode s ≤ i+1 ∧ s ≤ g.t (g.ceilNode s) := by
    change i ≤ (if g.t i=s then i else i+1) ∧ _
    unfold ceilNode
    dsimp only [i]
    split <;> simp_all only [le_refl,Nat.le_succ,le_of_lt, and_self]
  have hleft : g.t (g.ceilNode s) ≤ s+g.size := by
    apply (nodes_mono g.grid.inc ha.2.1 hi').trans
    linarith only [hl,g.step hi']
  have hright : t-g.size ≤ g.t j := by
    unfold j
    linarith only [hv,g.step hj]
  have ho : g.ceilNode s < j := by
    apply lt_of_not_ge
    intro hj'
    have h := nodes_mono g.grid.inc hj' (ha.2.1.trans hi')
    linarith only [h,hleft,hright,h₂]
  refine ⟨hi.trans ha.1,ho,hj,hp.trans_le (nodes_mono g.grid.inc
    (Nat.sub_le_sub_right ha.1 _) ((Nat.sub_le _ _).trans (ho.le.trans hj.le))),
    ⟨ha.2.2,hleft⟩,⟨hright,hu⟩,?_⟩
  intro n hn
  constructor
  · rintro ⟨hn₁,hn₂⟩
    constructor
    · by_contra! h
      by_cases he : g.t i=s
      · rw [show g.ceilNode s=i from if_pos he] at h
        exact (g.grid.inc n hn).not_ge
          ((nodes_mono g.grid.inc h hi'.le).trans (he.le.trans hn₁))
      have h₀ : n ≤ i := Nat.le_of_lt_succ (h.trans_le ha.2.1)
      exact he (le_antisymm hl (hn₁.trans (nodes_mono g.grid.inc h₀ hi'.le)))
    · by_contra! h
      exact hv.not_ge ((nodes_mono g.grid.inc (Nat.succ_le_succ h) hn).trans hn₂)
  · rintro ⟨hn₁,hn₂⟩
    exact ⟨ha.2.2.trans (nodes_mono g.grid.inc hn₁ hn.le),
      (nodes_mono g.grid.inc hn₂ hj.le).trans hu⟩

end Schedule

end CNSAV.Paper
