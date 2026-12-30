import CNSAV.CommonInitial
import CNSAV.UniformWeight
import CNSAV.ContinuumExistence

/-! Mesh-uniform smoothing and the two small-time limits for the original Galerkin equations. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Paper Paper.Partition
variable {κ β A C M r d α G T R ε : ℝ} {e : Element} {B : Radii Ω}
    {l : Level Ω A e} {K : Velocity Ω →L[ℝ] Velocity Ω} {x : Velocity Ω}
    {g : Schedule T α G} {f : ℝ → Velocity Ω}

/-- Semidiscrete regularity for arbitrary mixed families on the polygon.
The continuous solution, all derivative coefficients and a common
smallness modulus precede the index set, element choices, triangulations
and paths. No time partition or mesh refinement hypothesis occurs. -/
theorem semidiscrete_regularity (lit : ArticleInputs Ω) (hκ : 1 ≤ κ) (hb : 0 < β)
    (hx : x ∈ free Ω) (ht : 0 < T) :
    ∃ (f : ℝ → Velocity Ω) (A L : ℝ) (b₀ : ℝ → ℝ),
      PhysicalSolution x T f ∧ 1 ≤ L ∧ (∀ δ, 0 < δ → 0 < b₀ δ) ∧
      Tendsto (initialMaximum (fun s => normAt 0 (f s)+‖grad Ω (f s)‖))
        (𝓝[>] 0) (𝓝 0) ∧
      ∀ (ι : Type) (e : ι → Element) (n : ι → ℕ) (h : ι → ℝ)
        (mesh : ∀ i, Triangulation Ω (n i) (h i) κ), (∀ i, InfSup (mesh i) (e i) β) →
        ∃ (l : ∀ i, Level Ω A (e i)) (w : ∀ i, MixedPath (l i) x),
          (∀ i, (l i).onMesh (mesh i) ∧ (∀ v : MixedPath (l i) x, v=w i) ∧
            (l i).Smoothing x f T L b₀) ∧
          TendstoUniformly (fun b i => initialMaximum (w i).initialNorm b)
            (fun _ => 0) (𝓝[>] 0) ∧
          ∀ ε ∈ Ioo (0:ℝ) (1/2), TendstoUniformly
            (fun s i => (w i).weight f ε s) (fun _ => 0) (𝓝[>] 0) := by
  obtain ⟨B,C,M,A,K,a,b,ref,hs,sol⟩ := Literature.prepare lit.toClassicalResults hκ hb quarter_order
  obtain ⟨f,hf,R,hR,ex⟩ := lit.equation.physical hs a.poincare sol hx ht
  obtain ⟨_,st⟩ := lit.strong _ quarter_order
  obtain ⟨b₀,h₀,all⟩ := a.smoothing b quarter_order hR ex st
  have hp : ∀ δ, 0 < δ → 0 < b₀ δ := fun δ hδ => (h₀ δ hδ).1
  refine ⟨f,A,meshCost (1/4) A B.b,b₀,hf,meshCost_one _ _ _,hp,
    continuous_initial_limit ht h₀,?_⟩
  intro ι e n h mesh inf
  choose l hm _ m using fun i => a.level b quarter_order hb sol hs ref (mesh i) (inf i)
  let w := fun i => Classical.choice ((l i).mixed_path x)
  have sm := fun i => all (e i) (l i) (m i)
  exact ⟨l,w,fun i => ⟨hm i,fun v => v.unique (m i) (w i),sm i⟩,
    Level.Smoothing.uniform_initial sm ht hp w,
    fun ε he => Level.Smoothing.uniform_weight sm ht hp hf w he (lit.strong ε he).choose_spec⟩

end CNSAV.Domain
