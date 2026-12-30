import CNSAV.ExperimentLoad
import CNSAV.ReferenceComparison
import CNSAV.TerminalStudy
import CNSAV.NormalizedTrials
import CNSAV.TileStability

/-! Uniform convergence and the comparison formulas used on a single fitted mesh. -/

namespace CNSAV.Experiment
open FEM Domain Set Filter Paper Paper.Partition
open scoped RealInnerProductSpace Topology

variable {A α d p : ℝ} {k m n i : ℕ} {e : Element} {l : Level box A e}
variable {G ε : ℝ} {f : ℝ → Velocity box} {c : TimeChoice} {z : Datum}
    {D : Ioo (0:ℝ) (1/2) → SpatialChoice} {g s : Schedule 1 α G}

/-- Results on a fitted mesh at T=1. All bounds, as well as the
continuous solution, will be chosen before k and the element. -/
structure FittedStudy (l : Level box A e) (k : ℕ) (z : Datum) (f : ℝ → Velocity box)
    (α G d : ℝ) (c : TimeChoice) (D : Ioo (0:ℝ) (1/2) → SpatialChoice) : Prop where
  /-- All breakpoints are on the mesh. -/
  fitted : 3 ≤ k
  /-- Initial formulas for the two data including the vanishing tail. -/
  data : InitialAssembly l k
  /-- Finite-sum spatial matrices at the required precision. -/
  matrices : Nonempty (Assembly l)
  /-- Equivalence of the actual linear solves and the projected equations. -/
  algorithm : l.Algorithm 1 z.velocity
  /-- A common mixed trajectory for all time grids. -/
  mixed : Nonempty (MixedPath l z.velocity)
  /-- The predicted method is always well posed. -/
  computed : ∀ g : Schedule 1 α G, Nonempty (PredictedRun l g z.velocity d)
  /-- The convergence estimates for the original schedule. -/
  estimates : ∀ ε, ∀ he : ε ∈ Ioo (0:ℝ) (1/2),
    l.RatesAt z.velocity f 1 α G d c ε ((D ⟨ε,he⟩).bound ε 1)
  /-- The two observed gradient discrepancies for the eightfold and
  sixteenfold time refinements. -/
  midpoint : ∀ (g : Schedule 1 α G) (u : PredictedRun l g z.velocity d)
      (y : Subrun l g 16 z.velocity d) (v : Subrun l g 8 z.velocity d),
    g.size ≤ c.step →
      l.measured g (1/8) (stageValue (cutoff g.N g.t d) g.t u.U) (y.sample (L := 8)) ≤
        stageCost 1 (1/8) c*g.size^2 ∧
      l.measured g (1/8) (y.sample (L := 8)) (v.sample (L := 4)) ≤
        changeCost 1 (1/8) c*g.size^2

/-- Both pairs have a strictly positive uniform lower bound on
the physical dyadic meshes, even before the first fitted level. -/
theorem dyadic_stable :
    ∃ β : ℝ, 0 < β ∧ ∀ (e : Element) (k : ℕ), 1 ≤ k → InfSup (dyadic k) e β := by
  obtain ⟨β,hb,h⟩ := Tile.stable
  refine ⟨β,hb,fun e k hk => h e (2^k) ?_⟩
  simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hk)

/-- The fitted mixed systems for the datum z and power p. The time
choice and the spatial coefficients work for all fitted dyadic levels. -/
def FittedConclusion (z : Datum) (p α d : ℝ) : Prop :=
  ∃ (f : ℝ → Velocity box) (A : ℝ) (c : TimeChoice)
    (D : Ioo (0:ℝ) (1/2) → SpatialChoice),
    PhysicalSolution z.velocity 1 f ∧
    ∀ (e : Element) (k : ℕ), 3 ≤ k →
      ∃ l : Level box A e, FittedStudy l k z f α (factor p^3) d c D

private theorem on_fitted_mesh {β : ℝ}
    (stable : ∀ (e : Element) (k : ℕ), 1 ≤ k → InfSup (dyadic k) e β)
    (z : Datum) (hd : d ∈ Ioo (0:ℝ) 1)
    (h : UniformConvergence z.velocity Tile.shapeBound β 1 d α (referenceGrade (factor p^3) 1 α)) :
    FittedConclusion z p α d := by
  obtain ⟨f,A,c,D,_,_,_,_,_,_,_,_,hf,_,all⟩ := h
  refine ⟨f,A,c,D,hf,?_⟩
  intro e k hk
  obtain ⟨l,hl,r⟩ := all e _ _ (dyadic k) (stable e k (by omega))
  refine ⟨l,hk,initial_assembly hk hl,assembly_exists l,r.algorithm,r.mixed,
    fun g => l.predicted_exists g z.velocity hd.2,fun ε he =>
      (r.estimates ε he).restrict_grade (le_max_left _ _),?_⟩
  obtain ⟨w⟩ := r.mixed
  intro g v y s ht
  exact (r.estimates _ quarter_order).reference_errors r.algorithm w v y s ht
    (by norm_num) (by norm_num)

/-- Choose the stability and grading constants for all reported
meshes and both subdivisions from the article's background inputs. -/
theorem article_study (lit : ArticleInputs box)
    (z : Datum) (hd : d ∈ Ioo (0:ℝ) 1) (u : Exponent p α) :
    FittedConclusion z p α d := by
  obtain ⟨β,hb,stable⟩ := dyadic_stable
  exact on_fitted_mesh stable z hd (lit.convergence Tile.shape_one hb z.solenoidal hd.1 hd.2
    u.lo u.hi _)

/-- Establish the fitted estimates from the three basic references,
using the same stability constant and time grade. -/
theorem fitted_study (lit : Literature box)
    (z : Datum) (hd : d ∈ Ioo (0:ℝ) 1) (u : Exponent p α) :
    FittedConclusion z p α d := by
  obtain ⟨β,hb,stable⟩ := dyadic_stable
  exact on_fitted_mesh stable z hd (convergence lit Tile.shape_one hb z.solenoidal hd.1 hd.2
    u.lo u.hi _)

end CNSAV.Experiment
