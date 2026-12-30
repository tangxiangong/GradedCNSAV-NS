import CNSAV.Polygon
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Function.Jacobian

/-! Affine triangles and conforming triangulations of the polygon. The
change of variables for the two-point seminorm is on the product of
two copies of the plane, so it has the square of the area Jacobian. -/

namespace CNSAV.FEM
open Set Metric
open scoped RealInnerProductSpace
open MeasureTheory

/-- Three reference vertices. -/
def vertices : Set Plane :=
  {0,EuclideanSpace.single 0 1,EuclideanSpace.single 1 1}

/-- Closed unit reference triangle. -/
def reference : Set Plane := convexHull ℝ vertices

/-- Nondegenerate affine triangle, with either orientation allowed. -/
structure Triangle where
  /-- Invertible linear part of the reference map. -/
  frame : Plane ≃L[ℝ] Plane
  /-- Physical image of the origin. -/
  origin : Plane

namespace Triangle
variable (T : Triangle) {h A : ℝ}

/-- Reference-to-physical coordinate change. -/
noncomputable def map (x : Plane) := T.frame x+T.origin

/-- Physical closed triangle. -/
def cell := T.map '' reference

/-- Absolute Jacobian determinant of the affine map. -/
noncomputable def jac := |T.frame.toContinuousLinearMap.det|

/-- Every affine triangle has positive area factor. -/
theorem jac_pos : 0 < T.jac := abs_pos.mpr T.frame.toLinearEquiv.isUnit_det'.ne_zero

/-- The affine map extends to a bijection of the entire plane. -/
theorem bijective : Function.Bijective T.map :=
  ⟨fun _ _ he => T.frame.injective (add_right_cancel he),
    fun y => ⟨T.frame.symm (y-T.origin),by rw [map,T.frame.apply_symm_apply,sub_add_cancel]⟩⟩

/-- Constant derivative of the affine map. -/
theorem derivative (x : Plane) : HasFDerivAt T.map T.frame.toContinuousLinearMap x :=
  (hasFDerivAt_add_const_iff T.origin).mpr T.frame.toContinuousLinearMap.hasFDerivAt

/-- Physical triangles are convex. -/
theorem convex : Convex ℝ T.cell := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb he
  refine ⟨a • x+b • y,convex_convexHull ℝ vertices hx hy ha hb he,?_⟩
  rw [map,map_add,map_smul,map_smul,map,map,smul_add,smul_add,add_add_add_comm _ (a • T.origin),
    ← add_smul,he,one_smul]

/-- The cell boundary has area zero. -/
theorem frontier_null : volume (frontier T.cell)=0 := T.convex.addHaar_frontier volume

/-- Shape regularity and quasi-uniformity in reference coordinates.
The constant may be enlarged uniformly over a mesh family. -/
structure Shape (T : Triangle) (h A : ℝ) : Prop where
  /-- Positive scale. -/
  pos : 0 < h
  /-- Positive shape constant. -/
  one : 1 ≤ A
  /-- Lower affine singular value. -/
  lower : ∀ x y, (h/A)*‖x-y‖ ≤ ‖T.map x-T.map y‖
  /-- Upper affine singular value. -/
  upper : ∀ x y, ‖T.map x-T.map y‖ ≤ A*h*‖x-y‖
  /-- Area scaling. -/
  area : T.jac ≤ A*h^2

/-- Single-point change of variables on the plane. -/
theorem integral (g : Plane → ℝ) :
    (∫ x, g x)=T.jac*∫ x, g (T.map x) := by
  have e := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure Plane) MeasurableSet.univ
    (fun x _ => (T.derivative x).hasFDerivWithinAt) T.bijective.1.injOn g
  simpa only [image_univ,T.bijective.2.range_eq,Measure.restrict_univ,smul_eq_mul,
    integral_const_mul,jac] using e

/-- Product map for the pairs of points in a fractional seminorm. -/
noncomputable def pairMap := Prod.map T.map T.map

/-- The Jacobian factor for two points is the square of the one-point factor. -/
theorem pair_det :
    |(T.frame.toContinuousLinearMap.prodMap T.frame.toContinuousLinearMap).det|=T.jac^2 := by
  change |LinearMap.det (LinearMap.prodMap T.frame.toLinearEquiv.toLinearMap
    T.frame.toLinearEquiv.toLinearMap)|=_
  rw [LinearMap.det_prodMap,abs_mul,sq]
  rfl

/-- Two-point change of variables on the product of planes. -/
theorem pair_integral (g : Plane × Plane → ℝ) :
    (∫ x, g x)=T.jac^2*∫ x, g (T.pairMap x) := by
  letI : (volume : Measure (Plane × Plane)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have h := T.bijective.prodMap T.bijective
  have e := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure (Plane × Plane))
    MeasurableSet.univ (fun x _ => (HasFDerivAt.prodMap x (T.derivative x.1) (T.derivative x.2)).hasFDerivWithinAt) h.1.injOn g
  simpa only [image_univ,h.2.range_eq,Measure.restrict_univ,smul_eq_mul,integral_const_mul,
    T.pair_det,pairMap] using e

/-- Integrability transfers back through the affine product map. -/
theorem pair_integrable {g : Plane × Plane → ℝ} (hg : Integrable (fun x => g (T.pairMap x))) :
    Integrable g := by
  letI : (volume : Measure (Plane × Plane)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have h := T.bijective.prodMap T.bijective
  have e := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul (volume : Measure (Plane × Plane))
    MeasurableSet.univ (fun x _ => (HasFDerivAt.prodMap x (T.derivative x.1) (T.derivative x.2)).hasFDerivWithinAt) h.1.injOn g
  rw [image_univ,h.2.range_eq,integrableOn_univ,integrableOn_univ] at e
  exact e.mpr (hg.const_mul _)

end Triangle

/-- A finite conforming partition of the original polygon. The mesh
size is exactly the maximal diameter and the same shape bound is used
for all triangles. -/
structure Triangulation (Ω : Polygon) (n : ℕ) (h A : ℝ) where
  /-- The indexed affine maps. -/
  elem : Fin n → Triangle
  /-- The closed elements cover precisely the closed domain. -/
  cover : (⋃ i, (elem i).cell)=closure Ω.region
  /-- Element interiors are disjoint. -/
  disjoint : Pairwise (fun i j => Disjoint (interior (elem i).cell) (interior (elem j).cell))
  /-- Each pair meets in a common face, allowing the empty face. -/
  conforming : ∀ i j, i ≠ j →
    (elem i).cell ∩ (elem j).cell=convexHull ℝ ((elem i).map '' vertices ∩ (elem j).map '' vertices)
  /-- Diameter upper bound. -/
  diameter : ∀ i, Metric.diam (elem i).cell ≤ h
  /-- A largest element exists. -/
  largest : ∃ i, Metric.diam (elem i).cell=h
  /-- Uniform affine shape estimates. -/
  shape : ∀ i, (elem i).Shape h A

end CNSAV.FEM
