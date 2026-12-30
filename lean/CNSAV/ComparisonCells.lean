import CNSAV.LocalComparison
import CNSAV.CompactConsistency

/-! Uniform diffusion and convection consistency on the complete steps, with the actual projected extrapolated advector. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Paper Paper.Partition
variable {A α G T R ε δ s t : ℝ} {e : Element} {l : Level Ω A e}
    {L : ℕ → Level Ω A e} {x y z : Velocity Ω} {f : ℝ → Velocity Ω}
    {g : Schedule T α G} {grids : ℕ → Schedule T α G} {i m n : ℕ}
    {b : ∀ i, Run (L i) (grids i) x}

/-- The diffusion pairing from the scalar momentum test. -/
noncomputable def Run.testDiffusion (v : Run l g x) (z : Velocity Ω) (n : ℕ) :=
  l.diffusion z (v.average n)

/-- The convection pairing before multiplication by the scalar stage. -/
noncomputable def Run.testConvection (v : Run l g x) (z : Velocity Ω) (n : ℕ) :=
  l.trilinear z (history g.t v.velocity n) (history g.t v.velocity n)

/-- A second projection of the velocity history does not change it. -/
theorem Run.lift_history (v : Run l g x) (n : ℕ) :
    l.lift (history g.t v.velocity n)=history g.t v.velocity n := by
  have h (k : ℕ) : l.lift (v.velocity k)=v.velocity k :=
    congrArg (fun y : l.space.mass => (y : Velocity Ω)) (l.fixed (v.U k))
  unfold history
  split <;> simp only [map_sub,map_smul,h]

namespace LocalComparison
variable (h : LocalComparison b f s t)
    (p : Refinement L) (d : TestDense (helm Ω) (core Ω Plane))
    (hd : TraceDensity Ω) (hz : z ∈ core Ω Plane) (hp : z ∈ free Ω)
include h

/-- Continuity on the retained time interval. -/
theorem continuous : ContinuousOn f (Icc s t) :=
  h.exact.continuous.mono (Icc_subset_Icc h.pos.le h.stop.le)

include p d hd hz hp

/-- Compactness of the exact velocity image and a single pair of
uniform consistency bounds yield convergence on each retained cell,
without any dependence on the number of such cells. -/
theorem cell_bounds (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ n, (grids i).ceilNode s ≤ n →
      n < cutoff (grids i).N (grids i).t t →
      ∀ r ∈ Icc ((grids i).t n) ((grids i).t (n+1)),
      |(b i).testDiffusion z n-⟪-laplace Ω z,f r⟫| ≤ ε ∧
      ‖(L i).flux (history (grids i).t (b i).velocity n)-f r‖ ≤ ε ∧
      |(b i).testConvection z n-weakLoad (f r) (f r) z| ≤ ε := by
  have hs := isCompact_Icc.image_of_continuousOn h.continuous
  have hf : f '' Icc s t ⊆ free Ω := by
    rintro _ ⟨r,hr,rfl⟩
    exact h.exact.solenoidal hd ⟨h.pos.trans_le hr.1,hr.2.trans h.stop.le⟩
  obtain ⟨δ,hδ,ht⟩ := p.compact_consistency d hz hp hs hf hd he
  filter_upwards [h.inner,h.arguments hδ,ht] with i hi hu hv n hl hr r h₀
  obtain ⟨h₁,h₂⟩ := hu n hl hr r h₀
  have hw := hv _ (mem_image_of_mem _ (hi.interval hl hr h₀)) _ _ h₁ h₂
  rw [(b i).lift_history] at hw
  exact hw

/-- Two integrable limits are needed. The scalar coefficient
requires absolute convection values in the second sum. -/
theorem cell_limits :
    Schedule.CellLimit grids s t (fun i => (b i).testDiffusion z)
      (fun r => ⟪-laplace Ω z,f r⟫) ∧
    Schedule.CellLimit grids s t (fun i n => |(b i).testConvection z n|)
      (fun r => |weakLoad (f r) (f r) z|) := by
  constructor
  · intro ε he
    filter_upwards [h.cell_bounds p d hd hz hp he] with i hi n hl hr r h₀
    exact (hi n hl hr r h₀).1
  · intro ε he
    filter_upwards [h.cell_bounds p d hd hz hp he] with i hi n hl hr r h₀
    exact (abs_abs_sub_abs_le _ _).trans (hi n hl hr r h₀).2.2

end LocalComparison

end CNSAV.Domain
