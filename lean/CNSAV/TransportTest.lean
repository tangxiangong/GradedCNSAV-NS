import CNSAV.CellMeasure
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Transport of compact tests and weak derivatives along affine element maps. -/

namespace CNSAV.FEM
open Set MeasureTheory Filter Metric
open scoped ContDiff ENNReal Topology RealInnerProductSpace

variable {Ω : Polygon} {n k : ℕ} {h A : ℝ} {mesh : Triangulation Ω n h A}
    {T : Triangle}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Plane → E} {g : Plane → Plane →L[ℝ] E} {φ : Plane → ℝ}

/-- The inverse affine change is smooth on the whole plane. -/
theorem Triangle.inverse_smooth (T : Triangle) : ContDiff ℝ ∞ T.change.symm := by
  change ContDiff ℝ ∞ (fun x => T.frame.symm (x-T.origin))
  exact T.frame.symm.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)

/-- Constant derivative of the inverse affine map. -/
theorem Triangle.inverse_derivative (T : Triangle) (x : Plane) :
    HasFDerivAt T.change.symm T.frame.symm.toContinuousLinearMap x := by
  simpa using (T.frame.symm.toContinuousLinearMap.hasFDerivAt (x := x-T.origin)).comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const T.origin)

/-- The transported scalar has smooth compact support inside
the open physical cell. -/
theorem Triangle.test (T : Triangle) (hφ : TestOn (interior reference) φ) :
    TestOn (interior T.cell) (φ ∘ T.change.symm) := by
  refine ⟨hφ.1.comp T.inverse_smooth,hφ.2.1.comp_homeomorph _,?_⟩
  change closure (T.change.symm ⁻¹' Function.support φ) ⊆ interior T.cell
  rw [← T.change.symm.preimage_closure]
  intro x hx
  have ht := hφ.2.2 (show T.change.symm x ∈ tsupport φ from hx)
  rw [← T.image_interior]
  exact ⟨_,ht,T.change.apply_symm_apply x⟩

/-- The two linear parts cancel on differentiating an element
test along the image of a reference direction. -/
theorem Triangle.test_derivative (T : Triangle) (hφ : ContDiff ℝ ∞ φ) (x v : Plane) :
    fderiv ℝ (φ ∘ T.change.symm) (T.map x) (T.frame v)=fderiv ℝ φ x v := by
  rw [((hφ.differentiable (by simp) (T.change.symm (T.map x))).hasFDerivAt.comp
    (T.map x) (T.inverse_derivative (T.map x))).fderiv,
    ContinuousLinearMap.comp_apply]
  change fderiv ℝ φ (T.change.symm (T.change x)) (T.frame.symm (T.frame v))=_
  rw [T.change.symm_apply_apply,T.frame.symm_apply_apply]

/-- The affine chain rule in weak form, with no boundary assumption
on the physical field. -/
theorem WeakDerivative.pull (h : WeakDerivative (interior T.cell) f g) :
    WeakDerivative (interior reference) (f ∘ T.map) (pullGradient T g) := by
  intro φ hφ v
  have hh := h _ (T.test hφ) (T.frame v)
  have he (x) : T.change.symm (T.map x)=x := T.change.symm_apply_apply x
  rw [T.cell_integral,T.cell_integral,← smul_neg] at hh
  simp only [Function.comp_apply,he,T.test_derivative hφ.1] at hh
  exact smul_right_injective E T.jac_pos.ne' hh

end CNSAV.FEM
