import CNSAV.FamilyPreparation
import CNSAV.PhysicalSolution
import CNSAV.PhysicalSpaces
import CNSAV.IntervalEvolution
import CNSAV.ComparisonAssembly

/-! The physical semidiscrete error on finite intervals without numerical time parameters. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Paper Paper.Partition
variable {κ β A C M r d α G T R ε : ℝ} {e : Element} {B : Radii Ω}
    {l : Level Ω A e} {K : Velocity Ω →L[ℝ] Velocity Ω} {x : Velocity Ω}
    {g : Schedule T α G} {f : ℝ → Velocity Ω}
variable {h : ℝ} {a : Heat K (helm Ω)} {z : SpatialChoice}

/-- Spatial error for the original weak velocity, paired with either
semidiscrete formulation posed only up to T. The coefficient D is fixed
before choosing the level with physical diameter h. -/
structure Level.SpatialAccuracy (l : Level Ω A e) (x : Velocity Ω) (T h ε D : ℝ) : Prop where
  /-- The projected Galerkin equation with the mass projection of x. -/
  projected : ∀ (g : ℝ → Velocity Ω), WeakSolution x T g → ∀ u,
    FlowOn l.space.identify l.convection (l.projectTo x) T u →
    ∀ t ∈ Ioc 0 T, ‖g t-(u t : Velocity Ω)‖ ≤ D*h^(2-2*ε)*t^(-1+ε)
  /-- Full mixed velocity and pressure, allowing either endpoint in S. -/
  mixed : ∀ (g : ℝ → Velocity Ω), WeakSolution x T g →
    ∀ S : Set ℝ, Ioo 0 T ⊆ S → S ⊆ Icc 0 T → ∀ u p,
      MixedEvolutionOn l.space.pair l.flux x T S u p →
      ∀ t ∈ Ioc 0 T, ‖g t-u t‖ ≤ D*h^(2-2*ε)*t^(-1+ε)

/-- Transfer the nonlinear integral estimate to any finite-interval
solution of the projected or mixed equations and any energy-class
solution, at the actual diameter of this triangulation. -/
theorem Level.Comparison.accuracy (cp : l.Comparison a x f T ε z)
    (he : ε ∈ Ioo (0:ℝ) (1/2)) (hf : PhysicalSolution x T f)
    (hw : l.IntervalAgreement x T) (w : MixedPath l x) (hh : l.size=h) :
    l.SpatialAccuracy x T h ε (|z.bound ε T|+1) := by
  have bound (g : ℝ → Velocity Ω) (hg : WeakSolution x T g) (s : ℝ) (hs : s ∈ Ioc 0 T) :
      ‖g s-(w.velocity s : Velocity Ω)‖ ≤ (|z.bound ε T|+1)*h^(2-2*ε)*s^(-1+ε) := by
    rw [← hf.unique_weak g hg (Ioc_subset_Icc_self hs),← hh]
    have hp := cp.positive
    have ht := hs.1
    apply (cp.bound he hf.continuous w hs).trans
    gcongr
    exact (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  constructor
  · intro g hg u hu t ht
    rw [((hw.projected w u).mp hu) (Ioc_subset_Icc_self ht)]
    exact bound g hg t ht
  · intro g hg S ho hc u p hu t ht
    rw [((hw.mixed w S ho hc u p).mp hu).1 (Ioc_subset_Icc_self ht)]
    exact bound g hg t ht

/-- The spatial theorem on the polygon for fixed mass data x and every
positive finite horizon T. Coefficients at all spatial losses are chosen
before either mixed element or triangulation. The theorem does not
require a time partition, a switch, or a discrete smallness hypothesis. -/
theorem ArticleInputs.spatial (lib : ArticleInputs Ω) (hκ : 1 ≤ κ) (hb : 0 < β)
    (hx : x ∈ free Ω) (ht : 0 < T) :
    ∃ (f : ℝ → Velocity Ω) (A : ℝ) (D : Ioo (0:ℝ) (1/2) → ℝ),
      PhysicalSolution x T f ∧ (∀ ε, 0 < D ε) ∧
      ∀ (e : Element) (n : ℕ) (h : ℝ) (mesh : Triangulation Ω n h κ),
        InfSup mesh e β → ∃ l : Level Ω A e, l.onMesh mesh ∧ Conforming.Description l ∧
          Nonempty (MixedPath l x) ∧ l.IntervalAgreement x T ∧
          ∀ ε : Ioo (0:ℝ) (1/2), l.SpatialAccuracy x T h ε (D ε) := by
  obtain ⟨B,C,M,A,K,p,b,ref,hs,sol⟩ :=
    Literature.prepare lib.toClassicalResults hκ hb quarter_order
  obtain ⟨f,hf,R,hR,ex⟩ := lib.equation.physical hs p.poincare sol hx ht
  obtain ⟨path,_⟩ := p.homogeneous hs sol
  choose Cε st using fun ε : Ioo (0:ℝ) (1/2) => lib.strong ε ε.property
  let z := fun ε : Ioo (0:ℝ) (1/2) => spatialChoice ex (st ε) ε.property hR A (1/4) B.b
  refine ⟨f,A,fun ε => |(z ε).bound ε T|+1,hf,fun _ => by positivity,?_⟩
  intro e n h mesh inf
  obtain ⟨l,hm,_,m⟩ := p.level b quarter_order hb sol hs ref mesh inf
  obtain ⟨w⟩ := l.mixed_path x
  have agree : l.IntervalAgreement x T := m.interval_agreement ht
  refine ⟨l,hm,Conforming.describe l,⟨w⟩,agree,?_⟩
  intro ε
  have cp := p.comparison b quarter_order ex hR ε.property (st ε) m path
  exact cp.accuracy ε.property hf agree w hm.1

end CNSAV.Domain
