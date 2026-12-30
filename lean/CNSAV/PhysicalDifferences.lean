import CNSAV.OrdinaryInterpolation
import CNSAV.CellWeights
import CNSAV.BrokenFields

/-! From zero-extended differences to the intrinsic fractional spaces on the polygon. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ} {hs : strong Ω ≤ bounded Ω}

/-- Each weak Cartesian derivative is controlled by the intrinsic
order 1+r norm, with no extension across the polygon boundary. -/
theorem fractional_derivative (hu : u ∈ (sobolev Ω r).high.space) (j : Fin 2) :
    derivative Ω j u ∈ (sobolev Ω r).low.space ∧
    (sobolev Ω r).low.size (derivative Ω j u) ≤ (sobolev Ω r).high.size u := by
  have hg : grad Ω u ∈ (fractionalClass Tensor (area Ω) r).space := hu.2
  obtain ⟨hm,he⟩ := fractional_contract (columnMap j) (column_bound j) hg
  exact ⟨hm,he.trans (le_add_of_nonneg_left (norm_nonneg _))⟩

private theorem combination {a b q : ℝ} (hc : 1 ≤ C) (ha : 2*(1+C)^2 ≤ A)
    (hq : b^2 ≤ q) : ((1+C)*a+b)^2 ≤ A*(a^2+q) := by
  have h : 2 ≤ 2*(1+C)^2 := by nlinarith
  linarith only [sq_nonneg ((1+C)*a-b),mul_le_mul_of_nonneg_right h (sq_nonneg b),
    mul_le_mul_of_nonneg_left hq (by linarith : 0 ≤ 2*(1+C)^2),
    mul_le_mul_of_nonneg_right ha (add_nonneg (sq_nonneg a) ((sq_nonneg b).trans hq))]

/-- The two criteria used for element assembly follow by restriction
of the double integrals. Poincaré enters only in the gradient case. -/
theorem physical_differences (pc : Poincare Ω C) (hc : 1 ≤ C) (ha : 2*(1+C)^2 ≤ A)
    (v : ReferenceExtension Plane r A) (t : ReferenceExtension Tensor r A)
    (hs : strong Ω ≤ bounded Ω) : DifferenceSpaces (fields hs) (coords Ω) (sobolev Ω r) r A := by
  refine ⟨?_,?_,v,t⟩
  · exact mass_criterion Ω Plane r (by nlinarith)
  · intro x hd hx
    obtain ⟨hm,he⟩ := fractional_restrict (u := grad Ω x) hx
    refine ⟨⟨dir_first _ hd,hm⟩,le_trans ?_ (combination (a := ‖grad Ω x‖) hc ha he)⟩
    apply pow_le_pow_left₀ ((sobolev Ω r).high.nonneg _)
    change ‖x‖+(‖grad Ω x‖+_) ≤ _
    rw [← add_assoc]
    exact add_le_add (pc.first hd) le_rfl

end CNSAV.Domain
