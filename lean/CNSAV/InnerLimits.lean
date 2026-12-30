import CNSAV.InnerNodes

/-! Boundary nodes and test times in the interval supporting the compactness argument. -/

namespace CNSAV.Paper
open Filter Set Partition
open scoped Topology RealInnerProductSpace

variable {T α A s t ε δ C : ℝ} {i j n m : ℕ} {g : Schedule T α A}
    {grids : ℕ → Schedule T α A}
namespace Schedule

/-- All nodes used to form the average and the two-point extrapolation
remain in the larger positive-time interval. -/
theorem Inner.node (h : g.Inner s t) (lo : g.ceilNode s-1 ≤ n)
    (hi : n ≤ cutoff g.N g.t t) : g.t n ∈ Icc (s/2) t :=
  ⟨h.previous.le.trans (nodes_mono g.grid.inc lo (hi.trans h.right.le)),
    (nodes_mono g.grid.inc hi h.right.le).trans h.final.2⟩

/-- The enclosed physical time range of every included step. -/
theorem Inner.interval (h : g.Inner s t)
    (lo : g.ceilNode s ≤ n) (hi : n < cutoff g.N g.t t) :
    Icc (g.t n) (g.t (n+1)) ⊆ Icc s t := by
  obtain ⟨h₁,h₂⟩ := (h.cells n (hi.trans h.right)).mpr ⟨lo,hi⟩
  exact Icc_subset_Icc h₁ h₂

/-- Each extrapolation time lies within two maximum steps of any
point of the current interval. -/
theorem Inner.near (h : g.Inner s t)
    (lo : g.ceilNode s ≤ n) (hi : n < cutoff g.N g.t t)
    {r : ℝ} (hr : r ∈ Icc (g.t n) (g.t (n+1))) (h₁ : n-1 ≤ m) (h₂ : m ≤ n+1) :
    dist (g.t m) r ≤ 2*g.size := by
  have hn := hi.trans h.right
  have h₃ : g.t n-g.t (n-1) ≤ g.size := by
    have := g.step (show n-1 < g.N+2 by omega)
    rw [Nat.sub_add_cancel (show 1 ≤ n by have := h.starts; omega)] at this
    exact this
  have hp : 0 < g.size := g.grid.grading.tau_pos
  have h₄ := nodes_mono g.grid.inc h₁ (h₂.trans hn)
  have h₅ := nodes_mono g.grid.inc h₂ hn
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith only [h₃,g.step hn,h₄,h₅,hr.1,hr.2,hp]

/-- Every refining sequence eventually contains all the complete
increments on a fixed interior interval. -/
theorem eventually_inner (h₀ : 0 < s) (hs : s < t) (ht : t < T)
    (hf : Tendsto (fun i => (grids i).size) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, (grids i).Inner s t := by
  filter_upwards [hf.eventually (gt_mem_nhds (by positivity : 0 < s/4)),
    hf.eventually (gt_mem_nhds (half_pos (sub_pos.mpr hs)))] with i hi hi'
  exact (grids i).inner_nodes hs ht hi.le (by linarith only [hi'])

/-- Endpoint convergence uses only the largest step and the two
contact inequalities. -/
theorem inner_limits (hf : Tendsto (fun i => (grids i).size) atTop (𝓝 0))
    (hi : ∀ᶠ i in atTop, (grids i).Inner s t) :
    Tendsto (fun i => (grids i).t ((grids i).ceilNode s)) atTop (𝓝 s) ∧
    Tendsto (fun i => (grids i).t (cutoff (grids i).N (grids i).t t)) atTop (𝓝 t) := by
  have h₁ := hf.const_add s
  have h₂ := hf.const_sub t
  rw [add_zero] at h₁
  rw [sub_zero] at h₂
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₁
    (hi.mono fun _ h => h.initial.1) (hi.mono fun _ h => h.initial.2),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' h₂ tendsto_const_nhds
    (hi.mono fun _ h => h.final.1) (hi.mono fun _ h => h.final.2)⟩

end Schedule

end CNSAV.Paper
