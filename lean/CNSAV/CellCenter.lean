import CNSAV.OscillationCenter
import CNSAV.CellPullback
import CNSAV.CellAssembly

/-! Affine scaling of constant approximation for vectors and operator-valued gradients. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Whole E} {G : Whole (Plane →L[ℝ] E)}
    {f : Plane → E} {g : Plane → Plane →L[ℝ] E}
    {B : Radii Ω} {x y z : Plane} {r s R M : ℝ}
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
namespace Increment
variable {T : Triangle} {h κ : ℝ}

/-- After pullback the squared approximation error costs two powers of the
actual cell scale. The upper singular value is used separately from the Jacobian. -/
theorem cell_center (ht : T.Shape h κ) (hf : Measurable f) (hg : StronglyMeasurable g)
    (hm : IntegrableOn (fun x => ‖f x‖^2) (interior T.cell))
    (he : IntegrableOn (fun x => ‖g x‖^2) (interior T.cell))
    (hw : WeakDerivative (interior T.cell) f g) :
    ∃ c : E, (∫ x in interior T.cell, ‖f x-c‖^2) ≤
      centerCost simplex*((κ*h)^2*(∫ x in interior T.cell, ‖g x‖^2)) := by
  have hp := cut_piece hf hg hm he hw
  obtain ⟨c,hc⟩ := center (Ω := simplex) hp.pulled
  have hq := hp.derivative ht
  rw [cut_mass] at hq
  refine ⟨c,?_⟩
  rw [T.cell_integral,smul_eq_mul]
  have h : (∫ x in interior reference, ‖f (T.map x)-c‖^2)=
      ∫ x, ‖((interior T.cell).indicator f ∘ T.map) x-c‖^2 ∂area simplex := by
    apply setIntegral_congr_fun isOpen_interior.measurableSet
    intro x hx
    simp only [Function.comp_apply,indicator_of_mem ((T.map_inside _).mpr hx)]
  rw [h]
  refine (mul_le_mul_of_nonneg_left hc T.jac_pos.le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hq (centerCost_nonneg _)

end Increment

end CNSAV.Domain
