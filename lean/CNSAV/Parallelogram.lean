import CNSAV.UnitSquare

/-! The experimental polygon and normalized changes of variables on its open interior. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
variable {i j k m n : ℕ} {x y z : Plane} {r s t a b c : ℝ} {φ ψ : Plane → ℝ}
    {T : Triangle} {Ω : Polygon}

/-- The closed experimental parallelogram. -/
def closedBox := F '' unitSquare

/-- Its open interior is the image of the open unit square. -/
theorem box_image : F '' interior unitSquare=interior closedBox :=
  F.toHomeomorph.image_interior _

/-- Parameter inequalities for the physical open domain. -/
theorem box_open (x : Plane) :
    F x ∈ interior closedBox ↔ x 0 ∈ Ioo (0:ℝ) 1 ∧ x 1 ∈ Ioo (0:ℝ) 1 := by
  rw [← box_image,F.injective.mem_set_image,square_open]

/-- It has nonempty interior since it contains the center. -/
theorem box_nonempty : (interior closedBox).Nonempty :=
  ⟨F !₂[1/2,1/2],(box_open _).mpr (by norm_num)⟩

/-- The physical box is compact. -/
theorem box_compact : IsCompact closedBox := square_compact.image F.continuous

/-- The physical box is convex. -/
theorem box_convex : Convex ℝ closedBox :=
  (convex_convexHull ℝ (corners : Set Plane)).linear_image F.toLinearEquiv.toLinearMap

/-- No part of the closed mesh is lost upon taking the closure of the domain. -/
theorem box_closure : closure (interior closedBox)=closedBox :=
  (box_convex.closure_interior_eq_closure_of_nonempty_interior box_nonempty).trans
    box_compact.isClosed.closure_eq

/-- The actual bounded convex polygon used for both numerical data. -/
noncomputable def box : Polygon where
  region := interior closedBox
  isOpen := isOpen_interior
  nonempty := box_nonempty
  bounded := box_compact.isBounded.subset interior_subset
  convex := box_convex.interior
  polygonal := by
    refine ⟨corners.map F.toEquiv.toEmbedding,?_⟩
    rw [box_closure,Finset.coe_map]
    exact F.toLinearEquiv.toLinearMap.image_convexHull _

/-- Coordinate test for membership in the problem domain. -/
theorem box_mem (x : Plane) :
    F x ∈ box.region ↔ x 0 ∈ Ioo (0:ℝ) 1 ∧ x 1 ∈ Ioo (0:ℝ) 1 := box_open x

/-- The inverse image of the experimental domain in parameter coordinates. -/
theorem parameter_mem (x : Plane) :
    x ∈ box.region ↔ F.symm x ∈ interior unitSquare := by
  rw [square_open,← box_mem,F.apply_symm_apply]

/-- Determinant of the linear transformation on the whole domain. -/
theorem box_jac : |F.toContinuousLinearMap.det|=752/25 := by
  rw [plane_det]
  norm_num [F_apply,axis]

/-- Change of variables on the domain, also valid for discontinuous integrands. -/
theorem box_integral (φ : Plane → ℝ) :
    (∫ z in box.region, φ z)=752/25*∫ z in interior unitSquare, φ (F z) := by
  change (∫ z in interior closedBox, φ z)=_
  have h (x : Plane) : HasFDerivAt F F.toContinuousLinearMap x :=
    F.toContinuousLinearMap.hasFDerivAt
  rw [← box_image,integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure Plane)
    isOpen_interior.measurableSet (fun x _ => (h x).hasFDerivWithinAt)
    F.injective.injOn,integral_smul,box_jac,smul_eq_mul]

end CNSAV.Experiment
