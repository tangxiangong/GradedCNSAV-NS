import CNSAV.RTEdgeLift
import CNSAV.RTBubbleIntegral

/-! The canonical RT₁ polynomial on the reference simplex and its eight moment equations. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace Raviart
variable {x y z v w : Plane} {f g : Plane → Plane} {T : Triangle}
    {i j : Fin 3} {s t a b c M : ℝ} {φ ψ : Plane → ℝ}
    {n : ℕ} {h A κ : ℝ} {mesh : Triangulation Ω n h A}
variable {d e : Fin 3 → ℝ × ℝ} {L : Plane →L[ℝ] Plane}

/-- The bubble parameter measures just the two still missing cell moments. -/
noncomputable def parameter (d : Fin 3 → ℝ × ℝ) (v : Plane) :=
  correct (v-∫ x in interior reference, edgeLift d x)

/-- The polynomial determined by six edge coefficients and a vector cell integral. -/
noncomputable def field (d : Fin 3 → ℝ × ℝ) (v x : Plane) :=
  edgeLift d x+bubble (parameter d v) x

/-- The reference interpolant of the given vector field. -/
noncomputable def project (f : Plane → Plane) :=
  field (data f) (∫ x in interior reference, f x)

/-- Every choice of the data produces a smooth polynomial. -/
theorem field_smooth (d : Fin 3 → ℝ × ℝ) (v : Plane) : ContDiff ℝ ∞ (field d v) :=
  (lift_smooth _).add (bubble_smooth _)

/-- Smoothness of the interpolant on the whole plane, including all edges. -/
theorem smooth (f : Plane → Plane) : ContDiff ℝ ∞ (project f) := field_smooth _ _

/-- The two cell moment equations hold simultaneously in the physical vector norm. -/
theorem cell (f : Plane → Plane) :
    (∫ x in interior reference, project f x)=∫ x in interior reference, f x := by
  unfold project field parameter
  rw [integral_add (on_reference (lift_smooth _).continuous)
    (on_reference (bubble_smooth _).continuous),correct_integral,add_sub_cancel]

/-- The reference normal component is exactly the orthogonal affine projection
of the original flux with respect to the unit parameter. -/
theorem normal (hf : Continuous f) (j : Fin 3) (t : ℝ) :
    trace (project f) j t=fit (trace f j) t := by
  have he (x y : Plane) : flux j (x+y)=flux j x+flux j y := by
    simp [flux,signedArea]
    ring
  rw [← data_flux hf,trace,project,field,he,bubble_flux,add_zero]
  rfl

/-- Linearity of the affine lift under subtraction of edge coefficients. -/
theorem lift_sub (d e : Fin 3 → ℝ × ℝ) (x : Plane) :
    edgeLift (d-e) x=edgeLift d x-edgeLift e x := map_sub (liftAt x) _ _

/-- Linearity of the affine lift under rescaling of all normal traces. -/
theorem lift_smul (a : ℝ) (d : Fin 3 → ℝ × ℝ) (x : Plane) :
    edgeLift (a • d) x=a • edgeLift d x := map_smul (liftAt x) _ _

end Raviart

end CNSAV.Domain
