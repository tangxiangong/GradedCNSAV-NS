import CNSAV.Homotheties
import CNSAV.PartialCongruence
import CNSAV.ClassicalTest

/-! Transport of compact tests by positive homotheties. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ} {hs : strong Ω ≤ bounded Ω}
variable {x y z : Whole Plane} {G H : Whole Tensor} {φ : Plane → ℝ} {f : Plane → Plane}
variable {c t : Plane} {s d : ℝ} {B : Radii Ω}

/-- The transformed scalar test still has compact support. -/
theorem zoom_test (c : Plane) (hp : 0 < s) (hφ : TestOn univ φ) :
    TestOn univ (φ ∘ zoom c s) :=
  ⟨hφ.1.comp (zoom_smooth c s),hφ.2.1.comp_homeomorph (zoomHomeo c hp),subset_univ _⟩

/-- Differentiation of the affine map about the chosen center. -/
theorem zoom_fderiv (c : Plane) (s : ℝ) (t : Plane) :
    HasFDerivAt (zoom c s) (s • ContinuousLinearMap.id ℝ Plane) t :=
  (((hasFDerivAt_id (𝕜 := ℝ) t).sub_const c).const_smul s).const_add c

/-- Derivative of the inverse test at the expanded point. -/
theorem zoom_derivative (c : Plane) (hp : 0 < s) (hφ : ContDiff ℝ ∞ φ) (t v : Plane) :
    fderiv ℝ (φ ∘ zoom c s⁻¹) (zoom c s t) v=s⁻¹*fderiv ℝ φ t v := by
  rw [((hφ.differentiable (by simp) _).hasFDerivAt.comp _ (zoom_fderiv _ _ _)).fderiv,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply,zoom_inverse c hp,map_smul,smul_eq_mul]

/-- Transport of the full classical scalar gradient. -/
theorem zoom_nabla (c : Plane) (hp : 0 < s) (hφ : ContDiff ℝ ∞ φ) (t : Plane) :
    nabla (φ ∘ zoom c s⁻¹) (zoom c s t)=s⁻¹ • nabla φ t := by
  ext i
  rw [nabla_apply,zoom_derivative c hp hφ,PiLp.smul_apply,smul_eq_mul,nabla_apply]

end CNSAV.Domain
