import CNSAV.PlaneFactors
import CNSAV.PhysicalHarmonic

/-! The explicit H^r product estimate for a single Cartesian component with the closed Bessel multiplier in the critical norm. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ} {hs : strong Ω ≤ bounded Ω}
variable {x y z : Whole Plane} {G H : Whole Tensor} {φ : Plane → ℝ} {f : Plane → Plane}
open Potential
variable {B : Radii Ω}

/-- Use the smooth scalar rule only on its stated domain and pass
to a rough field and its actual L² Bessel potential. -/
theorem rough_column (B : Radii Ω) (a : OrdinaryPlane r C) (p : SmoothPotential r C)
    (go : GrafakosOh r C) (hc : 1 ≤ C) (ha : planeCost C ≤ A)
    (hr : r ∈ Ioo (0:ℝ) (1/2))
    (hx : x ∈ (wholeHigh r).space) (hz : Lifts r x z)
    (hy : y ∈ (wholeLow r).space) (j : Fin 2) :
    componentMul j x y ∈ (wholeLow r).space ∧
      (wholeLow r).size (componentMul j x y) ≤ A^3*
        (planeLp 0 x*(wholeLow r).size y+planeLp r z*planeLp (1-r) y) := by
  have h₀ := zero_le_one.trans hc
  have h := (planeCost_lower h₀).trans ha
  have ht : r ∈ Ioo (0:ℝ) 1 := ⟨hr.1,by linarith only [hr.2]⟩
  have pn := plane_norms B a p hc ha hr
  have smooth := smooth_rule p go h₀ ((le_max_left _ _).trans ha)
  have he (v) (hv : v ∈ planeSmooth) :
      |(potentials r).potential r v-planeLp r z| ≤ A*wholeFirst.size (v-x) :=
    (hz.core_variation p h₀ ht hx.1 hv).trans (mul_le_mul_of_nonneg_right h (wholeFirst.nonneg _))
  exact pn.sharp_product hr smooth a.lowCore a.highCore (fractional_closed _ _ _)
    hx hy he j

end CNSAV.Domain
