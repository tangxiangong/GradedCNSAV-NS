import CNSAV.InwardBudget
import CNSAV.BudgetGradient
import CNSAV.InterpolationConstants

/-! Full ordinary Sobolev interpolation derived from the geometry of the given polygon. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Scale

/-- The four ordinary interpolation and embedding estimates on every
admissible polygon, with a common constant fixed before any mesh or field. -/
theorem ordinary_interpolation (Ω : Polygon) (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) :
    ∃ C : ℝ, 1 ≤ C ∧ OrdinaryInterpolation Ω r C := by
  obtain ⟨A,ha,h⟩ := Upper.polygon_budget Ω hr
  obtain ⟨c,hc⟩ := Critical.region_density Ω
  obtain ⟨C,h₀,h₁,h₂,h₃,h₄⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((eventually_ge_atTop A).and ((eventually_ge_atTop (Increment.lowerCost r)).and
      ((eventually_ge_atTop (Increment.higherCost r)).and
        (eventually_ge_atTop (Critical.cost r c)))))).exists
  refine ⟨C,h₀,?_,?_,?_,?_⟩
  · intro v hv
    have hn := (sobolev Ω r).low.nonneg v
    exact budget_enlarge (h _ hv) (mul_nonneg ha hn) (mul_le_mul_of_nonneg_right h₁ hn)
  · intro v b hb hu
    obtain ⟨hv,he⟩ := Increment.lower_budget hr hb hu
    exact ⟨hv,he.trans (mul_le_mul_of_nonneg_right h₂ hb)⟩
  · intro v hv b hb hu
    obtain ⟨hm,he⟩ := Increment.higher_budget hv hr hb hu
    exact ⟨hm,he.trans (mul_le_mul_of_nonneg_right h₃ hb)⟩
  · intro v hv
    obtain ⟨hm,he⟩ := Critical.embedding hr hc (v := v) hv
    exact ⟨hm,he.trans (mul_le_mul_of_nonneg_right h₄ ((sobolev Ω r).low.nonneg v))⟩

end CNSAV.Domain
