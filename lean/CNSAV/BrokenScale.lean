import CNSAV.FixedDegree

/-! Uniform cell inequalities with both physical powers for all subcritical fractional orders. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {κ A r : ℝ}

/-- The full statement for all piecewise fields and the fractional
inverse estimate for each fixed degree. In each field, the constant
precedes the number of cells, diameter, and physical triangulation. -/
structure BrokenScale (Ω : Polygon) (κ r : ℝ) : Prop where
  /-- The two physical cell weights, with no trace condition on v. -/
  field : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E],
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) (h : ℝ) (mesh : Triangulation Ω n h κ)
      (v : Mass Ω E) (g : Mass Ω (Plane →L[ℝ] E)), CellDerivative mesh v g →
        v ∈ (fractionalClass E (area Ω) r).space ∧
        (fractionalClass E (area Ω) r).size v^2 ≤ C*cellWeights mesh r v g
  /-- Arbitrary finite component set and fixed polynomial degree. -/
  inverse : ∀ (ι : Type) [Fintype ι] (k : ℕ),
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (h : ℝ) (mesh : Triangulation Ω n h κ)
      (v : Mass Ω (EuclideanSpace ℝ ι)), Cellwise mesh k (rep v) →
        v ∈ (fractionalClass (EuclideanSpace ℝ ι) (area Ω) r).space ∧
        (fractionalClass (EuclideanSpace ℝ ι) (area Ω) r).size v ≤ C*h^(-r)*‖v‖
  /-- The same assertion for scalar polynomials. -/
  scalar : ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (h : ℝ) (mesh : Triangulation Ω n h κ)
    (v : Scalar Ω), (∀ i, LocalPoly (mesh.elem i) k (rep v)) →
      v ∈ (fractionalClass ℝ (area Ω) r).space ∧
      (fractionalClass ℝ (area Ω) r).size v ≤ C*h^(-r)*‖v‖

/-- Return a simultaneous set of bounds on the original polygon. -/
theorem broken_scale (Ω : Polygon) (κ : ℝ) (hr : r ∈ Ioo (0:ℝ) (1/2)) :
    BrokenScale Ω κ r := by
  constructor
  · intro E _ _ _ _ _ _
    exact broken_uniform Ω E κ hr
  · intro ι _ k
    exact fixed_uniform Ω ι k κ hr
  · exact fun k => scalar_uniform Ω k κ hr

/-- A level endowed with a larger analytical bound uses the same
cell maps, hence the same local distributional tests and integrals. -/
theorem BrokenScale.restrict (p : BrokenScale Ω A r) (ha : κ ≤ A) :
    BrokenScale Ω κ r := by
  constructor
  · intro E _ _ _ _ _ _
    obtain ⟨C,hc,h⟩ := p.field E
    exact ⟨C,hc,fun _ _ m => h _ _ (m.enlarge ha)⟩
  · intro ι _ k
    obtain ⟨C,hc,h⟩ := p.inverse ι k
    exact ⟨C,hc,fun _ _ m => h _ _ (m.enlarge ha)⟩
  intro k
  obtain ⟨C,hc,h⟩ := p.scalar k
  exact ⟨C,hc,fun _ _ m => h _ _ (m.enlarge ha)⟩

end CNSAV.Domain
