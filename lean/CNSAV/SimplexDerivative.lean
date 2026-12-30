import CNSAV.ReferenceIntegral
import CNSAV.Directional

/-! Integrating directional derivatives by taking Cartesian sections of the simplex. -/

namespace CNSAV.FEM
open Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology
variable {i j m n : ℕ} {x y a b : ℝ} {φ ψ : Plane → ℝ} {T : Triangle}

open Domain

/-- Coordinate slices move with unit speed along their axis. -/
theorem slice_derivative (i : Fin 2) (x y : ℝ) :
    HasDerivAt (slice i x) (axis i) y := by
  have h : slice i x=fun t : ℝ => slice i x 0+t • axis i := by
    ext t j
    fin_cases i <;> fin_cases j <;> simp [slice,axis]
  rw [h]
  simpa using ((hasDerivAt_id' y).smul_const (axis i)).const_add (slice i x 0)

/-- Boundary values of a smooth function give the integral of its
coordinate derivative along a line segment. -/
theorem slice_fundamental (hφ : ContDiff ℝ ∞ φ) (i : Fin 2) (x a b : ℝ) :
    (∫ y in a..b, fderiv ℝ φ (slice i x y) (axis i))=
      φ (slice i x b)-φ (slice i x a) := by
  have hc : Continuous (slice i x) :=
    continuous_iff_continuousAt.mpr (fun y => (slice_derivative i x y).continuousAt)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f := φ ∘ slice i x)
    (fun y _ => (hφ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
      y (slice_derivative i x y))
    ((((hφ.continuous_fderiv (by simp)).comp hc).clm_apply continuous_const).intervalIntegrable _ _)

/-- The reference element boundary condition in Cartesian sections. -/
def EdgeZero (φ : Plane → ℝ) :=
  ∀ (i : Fin 2) (x : ℝ), φ (slice i x 0)=0 ∧ φ (slice i x (1-x))=0

/-- Integration of any first derivative of a smooth bubble gives zero.
No distributional derivative of a characteristic function is used. -/
theorem simplex_zero (hφ : ContDiff ℝ ∞ φ) (hz : EdgeZero φ) (w : Plane) :
    (∫ z in interior reference, fderiv ℝ φ z w)=0 := by
  have h (i : Fin 2) : Continuous (fun z => fderiv ℝ φ z (axis i)) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hi (i) := ((h i).continuousOn.integrableOn_compact
    (μ := volume) compact_reference).mono_set interior_subset
  have he (i) : (∫ z in interior reference, fderiv ℝ φ z (axis i))=0 := by
    rw [reference_slices (h i) i]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    rw [open_integral _ (sub_nonneg.mpr hx.2.le),slice_fundamental hφ,
      (hz i x).1,(hz i x).2,sub_self]
  simp_rw [scalar_direction φ _ w]
  rw [integral_add ((hi _).const_mul _) ((hi _).const_mul _),
    integral_const_mul,integral_const_mul,he,he,mul_zero,mul_zero,zero_add]

end CNSAV.FEM
