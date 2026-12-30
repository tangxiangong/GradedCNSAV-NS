import CNSAV.CellWeights
import CNSAV.ElementAnalysis
import CNSAV.LargerConstants
import CNSAV.ReferenceExtension

/-! The full subcritical estimate for arbitrary broken H¹ fields with uniform shape bounds. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {n k : ℕ} {h A κ C : ℝ} {mesh : Triangulation Ω n h A}
    {E : Type*} [NormedAddCommGroup E] {v : Mass Ω E} {u : Fin n → Plane → E}
variable [NormedSpace ℝ E] {g : Mass Ω (Plane →L[ℝ] E)} {r : ℝ}
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Apply the broken estimate to the actual weak cell graph and
keep the mass and derivative powers separate in the physical sum.
No continuity of either representative is assumed on the skeleton. -/
theorem CellDerivative.fractional (a : CellDerivative mesh v g)
    (hr : r ∈ Ioo (0:ℝ) (1/2)) (ref : ReferenceExtension E r A) (ha : 2 ≤ A) (hh : h ≤ A) :
    v ∈ (fractionalClass E (area Ω) r).space ∧ (fractionalClass E (area Ω) r).size v^2 ≤
      2*brokenCost r A^2*cellWeights mesh r v g := by
  obtain ⟨b,hv,hm,hg⟩ := a.pieces
  obtain ⟨hw,he⟩ := broken_norm (mass_criterion Ω E r ha) (Submodule.mem_top (x := v))
    hr ref mesh.pos hh b hv (norm_nonneg _) le_rfl (norm_nonneg g) hm.le hg.le
  refine ⟨hw,(pow_le_pow_left₀ ((fractionalClass E (area Ω) r).nonneg v) he 2).trans ?_⟩
  rw [cell_weights]
  change (brokenCost r A*h^(-r)*(‖v‖+h*‖g‖))^2 ≤ _
  have h₁ : (‖v‖+h*‖g‖)^2 ≤ 2*(‖v‖^2+(h*‖g‖)^2) := by
    linarith only [sq_nonneg (‖v‖-h*‖g‖)]
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)).trans_eq (by ring)

/-- One coefficient for all discrete levels and arbitrary cellwise
H¹ data. The reference inequality is proved on the unit simplex.
The allowed shape bound need not dominate either domain constant. -/
theorem broken_uniform (Ω : Polygon) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (κ : ℝ) (hr : r ∈ Ioo (0:ℝ) (1/2)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) (h : ℝ) (mesh : Triangulation Ω n h κ)
      (v : Mass Ω E) (g : Mass Ω (Plane →L[ℝ] E)), CellDerivative mesh v g →
        v ∈ (fractionalClass E (area Ω) r).space ∧
        (fractionalClass E (area Ω) r).size v^2 ≤ C*cellWeights mesh r v g := by
  obtain ⟨R,ref⟩ := reference_extension E hr
  obtain ⟨A,hκ,ha,hd,he⟩ := ((eventually_ge_atTop κ).and ((eventually_ge_atTop (2:ℝ)).and
    ((eventually_ge_atTop (Metric.diam Ω.region)).and (eventually_ge_atTop R)))).exists
  refine ⟨max 1 (2*brokenCost r A^2),le_max_left _ _,?_⟩
  intro n h mesh v g hg
  have hh : CellDerivative (mesh.enlarge hκ) v g := hg
  obtain ⟨hv,hv'⟩ := hh.fractional hr (enlarge_reference ref he) ha ((diameter_bound mesh).trans hd)
  have hm : 0 ≤ cellWeights mesh r v g := by rw [cell_weights]; positivity
  exact ⟨hv,hv'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hm)⟩

end CNSAV.Domain
