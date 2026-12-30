import CNSAV.UniformRefinement
import CNSAV.PredictionComparison

/-! Predicted convergence and unpredicted failure on actual mixed and temporal refinements of each polygon. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}

open Paper Paper.Partition

/-- A fixed solenoidal datum and a common spatial refinement on any
polygon. For either element, any positive prediction window and the
original grading, a joint diagonal exhibits both methods' limits. The
comparison holds for all refining time sequences of grading constant
2. For arbitrary grading constants see `prediction_comparison`. -/
def CommonRefinement (Ω : Polygon) (P : Prop) : Prop :=
  ∃ x ∈ free Ω, ∃ κ β : ℝ, 1 ≤ κ ∧ 0 < β ∧ ∃ p : ∀ e, MeshFamily Ω κ β e,
    (p .mini).count = (p .taylorHood).count ∧
    (p .mini).size = (p .taylorHood).size ∧
    (∀ i, HEq ((p .mini).mesh i) ((p .taylorHood).mesh i)) ∧
    (P → ∀ (e : Element) (T d α : ℝ),
      0 < d → d < T → (3:ℝ)/4 < α → α < 1 →
      ∃ (f : ℝ → Velocity Ω) (A : ℝ) (L : ℕ → Level Ω A e),
        PhysicalSolution x T f ∧ (∀ i, (L i).onMesh ((p e).mesh i)) ∧ Failure L x T α ∧
        (∃ (grids : ℕ → Schedule T α 2) (j : ℕ → ℕ), PredictionComparison L grids x f d j) ∧
        ∀ grids : ℕ → Schedule T α 2, Tendsto (fun n => (grids n).size) atTop (𝓝 0) →
          ∃ j, PredictionComparison L grids x f d j)

/-- Realize the abstract family comparison with concrete triangular
refinements for both pairs, using a grading factor of two. -/
theorem MeshComparison.realize {P : Prop} (h : MeshComparison Ω P) :
    CommonRefinement Ω P := by
  obtain ⟨x,hx,h⟩ := h
  obtain ⟨κ,β,ha,hb,p,hn,hs,hm⟩ := mixed_refinement Ω
  refine ⟨x,hx,κ,β,ha,hb,p,hn,hs,hm,?_⟩
  intro lit e T d α hd ht lo hi
  obtain ⟨f,A,L,hf,hL,hfail,compare⟩ := h κ β e (p e) lit ha hb T d α 2 hd ht lo hi
  obtain ⟨g,hg⟩ := Schedule.refining (hd.trans ht) lo hi
  exact ⟨f,A,L,hf,hL,hfail,⟨g,compare g hg⟩,compare⟩

/-- Counterexample and convergence on the same refinements, using
the single collection of classical results on Ω. -/
theorem ArticleInputs.counterexample (Ω : Polygon) : CommonRefinement Ω (ArticleInputs Ω) :=
  (ArticleInputs.prediction_comparison Ω).realize

/-- The common refinement conclusion with only the basic references
of the independent background verification supplied externally. -/
theorem counterexample (Ω : Polygon) : CommonRefinement Ω (Literature Ω) :=
  (prediction_comparison Ω).realize

end CNSAV.Domain
