import CNSAV.LocalStream
import CNSAV.ReferenceGeometry
import CNSAV.PlaneDeterminant

/-! The exact linear transformation and oriented elements in the numerical experiment. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
variable {i j k m n : ℕ} {x y z : Plane} {r s t a b c : ℝ} {φ ψ : Plane → ℝ}
    {T : Triangle} {Ω : Polygon}

/-- Map from the unit square, with rational coordinates as specified in the paper. -/
noncomputable def F : Plane ≃L[ℝ] Plane := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun x => !₂[8*x 0+8/5*x 1,6/5*x 0+4*x 1]
    invFun := fun x => !₂[(100*x 0-40*x 1)/752,(-30*x 0+200*x 1)/752]
    left_inv := by intro x; ext i; fin_cases i <;> simp <;> ring
    right_inv := by intro x; ext i; fin_cases i <;> simp <;> ring
    map_add' := by intro x y; ext i; fin_cases i <;> simp <;> ring
    map_smul' := by intro a x; ext i; fin_cases i <;> simp <;> ring }

/-- Cartesian components of the forward transformation. -/
theorem F_apply (x : Plane) : F x= !₂[8*x 0+8/5*x 1,6/5*x 0+4*x 1] := rfl

/-- Cartesian components of the inverse transformation. -/
theorem F_inverse (x : Plane) :
    F.symm x= !₂[(100*x 0-40*x 1)/752,(-30*x 0+200*x 1)/752] := rfl

/-- A triangle at parameter origin `x` and signed scale `s`.
Negative scale selects the opposite half of a small parallelogram. -/
noncomputable def slant (x : Plane) (hs : s ≠ 0) : Triangle :=
  ⟨(LinearEquiv.smulOfNeZero ℝ Plane s hs).toContinuousLinearEquiv.trans F,F x⟩

/-- The actual physical map of this element. -/
theorem slant_map (x : Plane) (hs : s ≠ 0) (y : Plane) :
    (slant x hs).map y=F (x+s • y) := by
  rw [map_add,add_comm]
  rfl

/-- Its linear part is obtained by scaling the fixed matrix. -/
theorem slant_frame (x : Plane) (hs : s ≠ 0) (y : Plane) :
    (slant x hs).frame y=s • F y := (map_smul F s y)

/-- The inverse scales the reference gradient by the reciprocal step. -/
theorem slant_inverse (x : Plane) (hs : s ≠ 0) (y : Plane) :
    (slant x hs).frame.symm y=s⁻¹ • F.symm y := by
  apply (slant x hs).frame.injective
  rw [ContinuousLinearEquiv.apply_symm_apply,slant_frame,map_smul,F.apply_symm_apply,
    smul_inv_smul₀ hs]

/-- Area scales by the square of the signed length times the exact determinant. -/
theorem slant_jac (x : Plane) (hs : s ≠ 0) :
    (slant x hs).jac=752/25*s^2 := by
  rw [Triangle.jac,plane_det]
  simp only [ContinuousLinearEquiv.coe_coe,slant_frame,F_apply,PiLp.smul_apply,smul_eq_mul]
  rw [← abs_of_nonneg (show (0:ℝ) ≤ 752/25*s^2 by positivity)]
  congr 1
  simp [axis]
  ring

end CNSAV.Experiment
