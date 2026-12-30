import CNSAV.DomainFamily
import CNSAV.CommonInitial
import CNSAV.InitialLimit
import CNSAV.PhysicalSolution
import CNSAV.RunLaws
import CNSAV.EndpointAlgorithm
import CNSAV.ProjectionProfile
import CNSAV.PhysicalSpaces
import CNSAV.RitzTheory
import CNSAV.InterpolationIdentities
import CNSAV.LinearEnergy
import CNSAV.IntervalEvolution
import CNSAV.PhysicalWindow
import CNSAV.PhysicalFront
import CNSAV.PhysicalForce

/-! Convergence for fixed finite-energy data on arbitrary admissible meshes of the polygon. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Paper Paper.Partition
variable {κ β A C M r d α G T R ε : ℝ} {e : Element} {B : Radii Ω}
    {l : Level Ω A e} {K : Velocity Ω →L[ℝ] Velocity Ω} {x : Velocity Ω}
    {g : Schedule T α G} {f : ℝ → Velocity Ω}

/-- Numerical initial windows chosen before either discretization.
For each fractional order the same cap works at every accuracy. -/
structure PrefixBounds (d : ℝ) where
  /-- End of the uniform initial interval at order r and tolerance ε. -/
  time : Ioo (0:ℝ) (1/2) → ℝ → ℝ
  /-- Bound on the maximum high energy plus the nodal dissipation. -/
  cap : Ioo (0:ℝ) (1/2) → ℝ
  /-- Strict positivity and separation from the physical switch. -/
  valid : ∀ r, 0 < cap r ∧ ∀ ε, 0 < ε → time r ε ∈ Ioo 0 (d/2)

/-- The simultaneous conclusions on a physical level, with all
constants fixed outside the choice of mesh. -/
structure Level.Convergence (l : Level Ω A e) (x : Velocity Ω) (f : ℝ → Velocity Ω)
    (T α G d : ℝ) (c : TimeChoice) (D : Ioo (0:ℝ) (1/2) → SpatialChoice)
    (L : ℝ) (b₀ : ℝ → ℝ) (path : Heat K (helm Ω))
    (σ : Ioo (0:ℝ) (1/2) → ℝ) (b₁ : ℝ) (q : PrefixBounds d) : Prop where
  /-- Pointwise mixed spaces, both L² projections and the scalar flux solve. -/
  elements : Conforming.Description l
  /-- Existence of the semidiscrete velocity and pressure. -/
  mixed : Nonempty (MixedPath l x)
  /-- Uniqueness including the pressure. -/
  unique : ∀ w v : MixedPath l x, w=v
  /-- Characterization of every solution posed only on the finite interval. -/
  interval : l.IntervalAgreement x T
  /-- Integer norms, polarized K identities and weighted power tests. -/
  interpolation : Scale.InterpolationIdentities l.space.identify A
  /-- Exact high test and coercive estimate for arbitrary sequences on the
  given velocity space, with no small-step condition or load hypothesis. -/
  forced : ∀ {N : ℕ} {t : ℕ → ℝ} {τ : ℝ}, Partition N t τ α G T →
    ∀ (U : ℕ → l.space.mass) (r : Ioo (0:ℝ) (1/2)) (n : ℕ), 2 ≤ n → n < N+2 →
      LinearEnergy l.space.identify (cutoff N t d) t U n r (Paper.Partition.normalize G T α)
  /-- Mixed Stokes projection with pressure and both endpoint estimates. -/
  ritz : l.RitzTheory
  /-- Physical mixed projection and compact-test estimates on this level. -/
  projection : l.Estimates
  /-- Estimates at every fractional order on this very same mixed space. -/
  orders : ∀ r : Ioo (0:ℝ) (1/2), l.FractionalBounds K r (σ r) b₁
  /-- Every initial numerical prefix including a single backward Euler step. -/
  early : ∀ (r : Ioo (0:ℝ) (1/2)) (ε : ℝ), 0 < ε →
    l.LocalPrefix x T α G d r ε (q.time r ε) (q.cap r)
  /-- The momentum residual with just the RT and integral mean suprema. -/
  load : l.PredictedLoad x T α G d L
  /-- The two physical nonlinear estimates with the previous maximum. -/
  nonlinear : ∀ r : Ioo (0:ℝ) (1/2), l.Nonlinear x T α G d r (meshCost r (σ r) b₁)
  /-- Uniform weighted estimates and a common interval of initial smallness. -/
  smoothing : l.Smoothing x f T L b₀
  /-- The continuous initial supremum on shrinking positive intervals. -/
  initial : Tendsto (initialMaximum (fun s => normAt 0 (f s)+‖grad Ω (f s)‖))
    (𝓝[>] 0) (𝓝 0)
  /-- Equivalence with the mixed endpoint algorithm and its physical pressure. -/
  algorithm : l.Algorithm T x
  /-- Solvability before imposing a small-step condition. -/
  computed : ∀ g : Schedule T α G, Nonempty (PredictedRun l g x d)
  /-- Exact per-interval switch and full endpoint equations for every computed trajectory. -/
  solver : ∀ g : Schedule T α G, PredictionMask (g.N+2) (cutoff g.N g.t d) g.t d ∧
    ∀ z : PredictedRun l g x d,
      l.EndpointScheme (g.N+2) (cutoff g.N g.t d) g.t T x z.U z.P z.S
  /-- The exponential SAV system, physical kinetic energy and reference averages. -/
  reference : ∀ w : MixedPath l x, w.Laws T
  /-- Uniqueness, linear solution formulas, stability and the prefix scalar bound. -/
  steps : ∀ (g : Schedule T α G) (z : PredictedRun l g x d), z.Laws
  /-- Dual Stokes bounds and nonlinear integral inequalities. -/
  integral : ∀ ε : Ioo (0:ℝ) (1/2), l.Comparison path x f T ε (D ε)
  /-- Every spatial loss, with the identical temporal conclusion. -/
  estimates : ∀ ε, ∀ he : ε ∈ Ioo (0:ℝ) (1/2),
    l.RatesAt x f T α G d c ε ((D ⟨ε,he⟩).bound ε T)

/-- The physical convergence conclusion for x, time horizon T, switch d
and grading (α,G) on the whole shape and stability family (κ,β).
All constants precede both the mesh and the numerical solution. -/
def UniformConvergence (x : Velocity Ω) (κ β T d α G : ℝ) : Prop :=
  ∃ (f : ℝ → Velocity Ω) (A : ℝ) (c : TimeChoice)
    (D : Ioo (0:ℝ) (1/2) → SpatialChoice) (L : ℝ) (b₀ : ℝ → ℝ)
    (K : Velocity Ω →L[ℝ] Velocity Ω) (path : Heat K (helm Ω))
    (σ : Ioo (0:ℝ) (1/2) → ℝ) (b₁ : ℝ) (q : PrefixBounds d),
    Homogeneous path ∧ PhysicalSolution x T f ∧ (∀ f', Solution x T f' → EqOn f f' (Icc 0 T)) ∧
    ∀ (e : Element) (n : ℕ) (h : ℝ) (mesh : Triangulation Ω n h κ),
      InfSup mesh e β → ∃ l : Level Ω A e, l.onMesh mesh ∧
        l.Convergence x f T α G d c D L b₀ path σ b₁ q

/-- The article's derivation from the independent background results.
The initial windows, step threshold, all orders of smoothing and all
spatial losses are chosen before either mesh. -/
theorem ArticleInputs.convergence (lit : ArticleInputs Ω) (hκ : 1 ≤ κ) (hb : 0 < β)
    (hx : x ∈ free Ω) (hd : 0 < d) (hdT : d < T)
    (lo : (3:ℝ)/4 < α) (hi : α < 1) (G : ℝ) :
    UniformConvergence x κ β T d α G := by
  have ht := hd.trans hdT
  obtain ⟨B,C,M,A,K,a,b,ref,hs,sol⟩ := Literature.prepare lit.toClassicalResults hκ hb quarter_order
  obtain ⟨f,hf,R,hR,ex⟩ := lit.equation.physical hs a.poincare sol hx ht
  obtain ⟨c,hc⟩ := common_choice ht lo hi G hd quarter_order
    (fields hs) (helm Ω) (core Ω Plane) A B.b x
  obtain ⟨σ,orders⟩ := Literature.all_orders lit.toClassicalResults B (a.one.trans b.lower) hb ref sol
  obtain ⟨win,cap,hw,pref⟩ :=
    common_prefix lit.toClassicalResults B (a.one.trans b.lower) hb ref hs sol hx hd hdT lo hi G
  obtain ⟨path,hpath⟩ := a.homogeneous hs sol
  have bounds (ε : Ioo (0:ℝ) (1/2)) :
      ∃ z : SpatialChoice, ∀ (e : Element) (l : Level Ω A e), l.Analysis K (1/4) →
        l.Comparison path x f T ε z ∧ l.RatesAt x f T α G d c ε (z.bound ε T) := by
    obtain ⟨Cε,st⟩ := lit.strong ε ε.property
    exact a.rates_at b quarter_order hR ex path hd hdT hc ε.property st
  choose D rates using bounds
  obtain ⟨_,st⟩ := lit.strong _ quarter_order
  obtain ⟨b₀,h₀,hb₀⟩ := a.smoothing b quarter_order hR ex st
  refine ⟨f,A,c,D,meshCost (1/4) A B.b,b₀,K,path,σ,B.b,⟨win,cap,hw⟩,hpath,
    hf,fun _ hf' => hf.toSolution.unique hf' hs a.four,?_⟩
  intro e n h mesh inf
  obtain ⟨l,hm,hinf,m⟩ := a.level b quarter_order hb sol hs ref mesh inf
  have a₀ := m.algorithm ht x
  refine ⟨l,hm,Conforming.describe l,l.mixed_path x,fun w v => w.unique m v,m.interval_agreement ht,
    Scale.interpolation_identities _ m.mesh.poincare (zero_le_one.trans m.mesh.elliptic.one),
    fun p U r _ => p.linear_energy hdT _ U r.property,
    m.ritz,a.test_bounds b quarter_order m,orders e l hinf,pref e l hinf,
    (a.fractional_bounds b quarter_order m).predicted,
    fun r => (orders e l hinf r).nonlinear,hb₀ e l m,
    continuous_initial_limit ht h₀,a₀,?_,
    fun g => ⟨(g.mask d).2,fun z => z.mixed a₀⟩,fun w => w.laws T,fun _ z => z.laws hdT,
    fun ε => (rates ε e l m).1,fun ε he => (rates ⟨ε,he⟩ e l m).2⟩
  intro g
  obtain ⟨U,Y,S,hz⟩ := a₀.exists_run (g.mask d).1
  exact ⟨hz.run⟩

/-- Reduce the background used for the physical convergence theorem to
the two elliptic shifts and the scalar product rule. This specialization
uses exactly the same bounds and the same mixed mesh family. -/
theorem convergence (lit : Literature Ω) (hκ : 1 ≤ κ) (hb : 0 < β)
    (hx : x ∈ free Ω) (hd : 0 < d) (hdT : d < T)
    (lo : (3:ℝ)/4 < α) (hi : α < 1) (G : ℝ) :
    UniformConvergence x κ β T d α G :=
  lit.article.convergence hκ hb hx hd hdT lo hi G

end CNSAV.Domain
