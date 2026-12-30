import CNSAV.NodalExtrema
import CNSAV.InnerIntegral

/-! Consequences of hypothetical nodal convergence of the unpredicted runs on a slightly larger time interval. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Paper Paper.Partition
variable {A α G T R ε δ s t : ℝ} {e : Element} {l : Level Ω A e}
    {L : ℕ → Level Ω A e} {x y z : Velocity Ω} {f : ℝ → Velocity Ω}
    {g : Schedule T α G} {grids : ℕ → Schedule T α G} {i m n : ℕ}
    {b : ∀ i, Run (L i) (grids i) x}

/-- The local convergence hypothesis tested in the contradiction
argument. The extra half interval accommodates both history nodes. -/
structure LocalComparison (b : ∀ i, Run (L i) (grids i) x)
    (f : ℝ → Velocity Ω) (s t : ℝ) : Prop where
  /-- Left endpoint away from the initial data. -/
  pos : 0 < s
  /-- Positive observed length. -/
  order : s < t
  /-- Interior right endpoint. -/
  stop : t < T
  /-- Exact equation at the prescribed datum. -/
  exact : Solution x T f
  /-- Independent refinement of the time mesh. -/
  fine : Tendsto (fun i => (grids i).size) atTop (𝓝 0)
  /-- Hypothetical uniform convergence on the enlarged window. -/
  error : Tendsto (fun i => (b i).maxError f (s/2) t) atTop (𝓝 0)

/-- Any node in the observation interval is bounded by the maximum,
with no requirement that the endpoints be nodes. -/
theorem Run.node_error (v : Run l g x) (hi : 1 ≤ i) (hi' : i ≤ g.N+2)
    (h : g.t i ∈ Icc s t) :
    ‖v.velocity i-f (g.t i)‖ ≤ v.maxError f s t :=
  le_of_not_gt fun he => (lt_irrefl _) (v.error_max ⟨i,hi,hi',h,he⟩)

namespace LocalComparison
variable (h : LocalComparison b f s t)
include h

/-- Both endpoint contacts occur after the two starts. -/
theorem inner : ∀ᶠ i in atTop, (grids i).Inner s t :=
  Schedule.eventually_inner h.pos h.order h.stop h.fine

/-- Uniform approximation of all three velocity values used by
the two discrete arguments on each retained interval. -/
theorem near_nodes (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ n, (grids i).ceilNode s ≤ n →
      n < cutoff (grids i).N (grids i).t t →
      ∀ r ∈ Icc ((grids i).t n) ((grids i).t (n+1)),
      ∀ m, n-1 ≤ m → m ≤ n+1 → ‖(b i).velocity m-f r‖ ≤ ε := by
  have hc := isCompact_Icc.uniformContinuousOn_of_continuous
    (h.exact.continuous.mono (Icc_subset_Icc (half_pos h.pos).le h.stop.le))
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp hc _ (half_pos he)
  filter_upwards [h.inner,h.fine.eventually (gt_mem_nhds (half_pos hδ)),
    h.error.eventually (gt_mem_nhds (half_pos he))] with i hi hf herr n hl hr r h₁ m h₂ h₃
  have hm := hi.node ((Nat.sub_le_sub_right hl 1).trans h₂) (h₃.trans hr)
  have ht := hi.interval hl hr h₁
  have hp : 1 ≤ m := by have := hi.starts; omega
  have hb := (b i).node_error (f := f) hp (h₃.trans (Nat.succ_le_of_lt (hr.trans hi.right))) hm
  have hh := hu _ hm r ⟨(half_lt_self h.pos).le.trans ht.1,ht.2⟩
    ((hi.near hl hr h₁ h₂ h₃).trans_lt (by linarith only [hf]))
  rw [dist_eq_norm] at hh
  exact (norm_sub_le_norm_sub_add_norm_sub _ (f ((grids i).t m)) _).trans
    ((add_le_add (hb.trans herr.le) hh.le).trans_eq (add_halves ε))

/-- The unequal-step history and arithmetic stage both converge
to the velocity everywhere on their own observed cell. -/
theorem arguments (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ n, (grids i).ceilNode s ≤ n →
      n < cutoff (grids i).N (grids i).t t →
      ∀ r ∈ Icc ((grids i).t n) ((grids i).t (n+1)),
        ‖(b i).average n-f r‖ ≤ ε ∧
        ‖history (grids i).t (b i).velocity n-f r‖ ≤ ε := by
  have hm := Schedule.one_multiplier T α G
  have h₁ : 0 < 2*Schedule.multiplier T α G := by linarith
  have h₂ := div_pos he h₁
  filter_upwards [h.inner,h.near_nodes h₂] with i hi hu n hl hr r h₀
  have hv := hu n hl hr r h₀
  have hn := hi.starts.trans hl
  constructor
  · exact (Schedule.average_near hn (hv n (by omega) (by omega))
      (hv _ (by omega) le_rfl)).trans (div_le_self he.le (by linarith))
  · apply ((grids i).history_near hn (hr.trans hi.right)
      (hv n (by omega) (by omega)) (hv _ le_rfl (by omega))).trans
    linarith only [div_mul_cancel₀ ε h₁.ne']

end LocalComparison

end CNSAV.Domain
