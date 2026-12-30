import CNSAV.ComparisonCells

/-! Strong convergence of both velocity traces in the interior observation interval under the nodal convergence hypothesis. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Paper Paper.Partition
variable {A α G T R ε δ s t : ℝ} {e : Element} {l : Level Ω A e}
    {L : ℕ → Level Ω A e} {x y z : Velocity Ω} {f : ℝ → Velocity Ω}
    {g : Schedule T α G} {grids : ℕ → Schedule T α G} {i m n : ℕ}
    {b : ∀ i, Run (L i) (grids i) x}
namespace LocalComparison
variable (h : LocalComparison b f s t)
    (p : Refinement L) (d : TestDense (helm Ω) (core Ω Plane))
    (hd : TraceDensity Ω) (hz : z ∈ core Ω Plane) (hp : z ∈ free Ω)
include h

/-- At any moving positive index inside the observation window
the velocity would converge to the value at the limiting time. -/
theorem endpoint {J : ℕ → ℕ} {r : ℝ} (hr : r ∈ Icc s t)
    (ht : Tendsto (fun i => (grids i).t (J i)) atTop (𝓝 r))
    (hj : ∀ᶠ i in atTop, (grids i).ceilNode s ≤ J i ∧ J i ≤ cutoff (grids i).N (grids i).t t) :
    Tendsto (fun i => (b i).velocity (J i)) atTop (𝓝 (f r)) := by
  have hm : ∀ᶠ i in atTop, (grids i).t (J i) ∈ Icc s t := by
    filter_upwards [h.inner,hj] with i hi hj
    exact ⟨hi.initial.1.trans (nodes_mono (grids i).grid.inc hj.1 (hj.2.trans hi.right.le)),
      (nodes_mono (grids i).grid.inc hj.2 hi.right.le).trans hi.final.2⟩
  have hc := (h.continuous _ hr).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ht,hm⟩)
  have he : Tendsto (fun i => (b i).velocity (J i)-f ((grids i).t (J i))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h.error
    filter_upwards [h.inner,hj] with i hi hj
    exact (b i).node_error (by have := hi.starts; omega)
      (hj.2.trans hi.right.le) (hi.node ((Nat.sub_le _ 1).trans hj.1) hj.2)
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using he.add hc

/-- Both velocity traces of the telescoped term. -/
theorem traces :
    Tendsto (fun i => (b i).velocity ((grids i).ceilNode s)) atTop (𝓝 (f s)) ∧
    Tendsto (fun i => (b i).velocity (cutoff (grids i).N (grids i).t t)) atTop (𝓝 (f t)) := by
  obtain ⟨hl,hr⟩ := Schedule.inner_limits h.fine h.inner
  exact ⟨h.endpoint (left_mem_Icc.mpr h.order.le) hl (h.inner.mono fun _ hi => ⟨le_rfl,hi.order.le⟩),
    h.endpoint (right_mem_Icc.mpr h.order.le) hr (h.inner.mono fun _ hi => ⟨hi.order.le,le_rfl⟩)⟩

end LocalComparison

end CNSAV.Domain
