import CNSAV.ReferenceElement
import Mathlib.MeasureTheory.Function.L2Space

/-! Open-element measures, affine change of variables and the mass identity. -/

namespace CNSAV.FEM
open Set MeasureTheory Filter Metric
open scoped ContDiff ENNReal Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] {f : Plane → E}

/-- The closed reference element is compact. -/
theorem compact_reference : IsCompact reference :=
  (show vertices.Finite by simp [vertices]).isCompact_convexHull

/-- The affine triangle map as a homeomorphism of the plane. -/
noncomputable def Triangle.change (T : Triangle) : Plane ≃ₜ Plane :=
  T.frame.toHomeomorph.trans (Homeomorph.addRight T.origin)

/-- Compactness of every physical closed element. -/
theorem Triangle.compact (T : Triangle) : IsCompact T.cell :=
  compact_reference.image T.change.continuous

/-- Affine transport identifies the two open cells. -/
theorem Triangle.image_interior (T : Triangle) :
    T.map '' interior reference=interior T.cell := T.change.image_interior _

/-- A point maps to the physical interior exactly when the point
lies in the interior of the reference cell. -/
theorem Triangle.map_inside (T : Triangle) (x : Plane) :
    T.map x ∈ interior T.cell ↔ x ∈ interior reference := by
  rw [← T.image_interior,T.bijective.1.mem_set_image]

/-- Change of variables for an arbitrary integrand on the open element. -/
theorem Triangle.cell_integral [NormedSpace ℝ E] (T : Triangle) (f : Plane → E) :
    (∫ x in interior T.cell, f x)=T.jac • ∫ x in interior reference, f (T.map x) := by
  rw [← T.image_interior,integral_image_eq_integral_abs_det_fderiv_smul
    (volume : Measure Plane) isOpen_interior.measurableSet
    (fun x _ => (T.derivative x).hasFDerivWithinAt) T.bijective.1.injOn,
    integral_smul]
  rfl

/-- Square integrability of continuous functions restricted to a compact set. -/
theorem compact_mass {K : Set Plane} (hc : IsCompact K) (hf : Continuous f) :
    MemLp f 2 (volume.restrict (interior K)) := by
  rw [memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable]
  exact ((hf.norm.pow 2).continuousOn.integrableOn_compact hc).mono_set interior_subset

variable {X : Type*} [MeasurableSpace X] {g : X → E} {μ : Measure X}

/-- For any square-integrable field the Hilbert exponent gives
the ordinary squared integral, also for operator-valued functions. -/
theorem l2_square (hf : MemLp g 2 μ) :
    ‖hf.toLp g‖^2=∫ x, ‖g x‖^2 ∂μ := by
  rw [Lp.norm_toLp,hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  norm_num
  have h : 0 ≤ ∫ x, ‖g x‖^2 ∂μ := integral_nonneg fun x => sq_nonneg _
  rw [ENNReal.toReal_ofReal (by positivity),← Real.sqrt_eq_rpow,Real.sq_sqrt h]

/-- Integrability of the squared norm of an L² field. -/
theorem mass_integrable (hf : MemLp g 2 μ) : Integrable (fun x => ‖g x‖^2) μ :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf

end CNSAV.FEM
