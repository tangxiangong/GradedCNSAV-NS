import CNSAV.LiftVariation
import CNSAV.OrdinaryPlane

/-! Critical exponents for nonsmooth Cartesian factors. The lifted first field is the same Bessel potential as in the L² graph closure. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ} {hs : strong Ω ≤ bounded Ω}
variable {x y z : Whole Plane} {G H : Whole Tensor} {φ : Plane → ℝ} {f : Plane → Plane}
variable {B : Radii Ω}

/-- The finite Lebesgue factor for the second field follows from the
strong critical embedding and the ordinary triangle inequality. -/
theorem low_variation (a : OrdinaryPlane r C) (hr : 0 < r) (hc : C ≤ A)
    (hx : x ∈ (wholeLow r).space) (hy : y ∈ (wholeLow r).space) :
    planeLp (1-r) y ≤ planeLp (1-r) x+A*(wholeLow r).size (y-x) := by
  have he := a.low _ ((wholeLow r).space.sub_mem hy hx)
  exact (Potential.lp_diff (by linarith) (a.low _ hx).1 he.1).trans
    (add_le_add le_rfl (he.2.trans
      (mul_le_mul_of_nonneg_right hc ((wholeLow r).nonneg _))))

/-- Obtain the two critical finite factors, including convergence
of the positive-order multiplier on arbitrary H¹ approximations. -/
theorem finite_factors (B : Radii Ω) (a : OrdinaryPlane r C) (p : SmoothPotential r C)
    (hc : 0 ≤ C) (ha : C ≤ A) (hr : r ∈ Ioo (0:ℝ) 1) :
    FiniteFactors (planeMaps B) (potentials r) (wholeLow r) r A := by
  refine ⟨fun _ hx _ hy => low_variation a hr.1 ha hx hy,?_⟩
  intro v hv
  obtain ⟨w,hw,_,he⟩ := Potential.strong_lift p hc hr hv
  refine ⟨w,he.trans (mul_le_mul_of_nonneg_right ha (wholeFirst.nonneg _)),?_⟩
  intro u hu
  exact (hw.core_variation p hc hr hv hu).trans
    (mul_le_mul_of_nonneg_right ha (wholeFirst.nonneg _))

end CNSAV.Domain
