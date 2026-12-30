import CNSAV.ReferenceGeometry

/-! Restriction of the two-point affine change of variables to an open triangle. -/

namespace CNSAV.FEM
open Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology
variable {i j m n : ℕ} {x y a b : ℝ} {φ ψ : Plane → ℝ} {T : Triangle}

/-- Open triangle pairs for the intrinsic reference integral. -/
def referencePairs : Set (Plane × Plane) := interior reference ×ˢ interior reference

/-- The product Jacobian is squared also after restricting both
variables to the same physical element. -/
theorem Triangle.pair_cell (T : Triangle) (g : Plane × Plane → ℝ) :
    (∫ p in interior T.cell ×ˢ interior T.cell, g p)=
      T.jac^2*(∫ p in referencePairs, g (T.pairMap p)) := by
  letI : (volume : Measure (Plane × Plane)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have he : T.pairMap '' referencePairs=interior T.cell ×ˢ interior T.cell := by
    rw [pairMap,referencePairs,prodMap_image_prod,T.image_interior]
  have hi := T.bijective.prodMap T.bijective
  rw [← he,pairMap,referencePairs,integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure (Plane × Plane))
    (isOpen_interior.prod isOpen_interior).measurableSet
    (fun p _ => (HasFDerivAt.prodMap p (T.derivative p.1) (T.derivative p.2)).hasFDerivWithinAt)
    hi.1.injOn,integral_smul,smul_eq_mul,T.pair_det]

end CNSAV.FEM
