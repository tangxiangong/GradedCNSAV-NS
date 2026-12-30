import CNSAV.ReferenceIntegral
import CNSAV.NormalCoordinates
import CNSAV.Directional

/-! Two independent RT₁ cell bubbles and their vanishing normal traces on the unit simplex. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace Raviart
variable {x y z v w : Plane} {f g : Plane → Plane} {T : Triangle}
    {i j : Fin 3} {s t a b c M : ℝ} {φ ψ : Plane → ℝ}
    {n : ℕ} {h A κ : ℝ} {mesh : Triangulation Ω n h A}

/-- Reference outward flux paired with the length of the chosen edge. -/
noncomputable def flux (j : Fin 3) (v : Plane) :=
  signedArea v ((side j).2-(side j).1)

/-- The reference normals in the order induced by the boundary parametrization. -/
theorem flux_eq (v : Plane) : flux 0 v= -v 1 ∧ flux 1 v=v 0+v 1 ∧ flux 2 v= -v 0 := by
  simp [flux,signedArea,side,axis]

/-- The two free directions left after fitting the normal flux.
The quadratic part is radial and the affine diagonal part removes its trace. -/
noncomputable def bubble (v x : Plane) := ⟪v,x⟫ • x-
  (x 0 • (v 0 • axis 0)+x 1 • (v 1 • axis 1))

/-- The reference bubble is a smooth vector polynomial. -/
theorem bubble_smooth (v : Plane) : ContDiff ℝ ∞ (bubble v) := by
  have hp (j : Fin 2) : ContDiff ℝ ∞ (fun x : Plane => x j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  exact ((innerSL ℝ v).contDiff.smul contDiff_id).sub
    (((hp 0).smul contDiff_const).add ((hp 1).smul contDiff_const))

/-- Coordinate formula for the radial polynomial, with no coordinate sum. -/
theorem bubble_coord (v x : Plane) (i : Fin 2) :
    bubble v x i=(v 0*x 0+v 1*x 1-v i)*x i := by
  fin_cases i <;> simp [bubble,PiLp.inner_apply,Fin.sum_univ_two,axis] <;> ring

/-- The bubble leaves the three fitted normal polynomials unchanged. -/
theorem bubble_flux (v : Plane) (j : Fin 3) (t : ℝ) :
    flux j (bubble v (refSide j t))=0 := by
  obtain ⟨h₀,h₁,h₂⟩ := refSide_eq t
  fin_cases j
  · erw [h₀,(flux_eq _).1,bubble_coord]
    simp
  · erw [h₁,(flux_eq _).2.1,bubble_coord,bubble_coord]
    simp
    ring
  · erw [h₂,(flux_eq _).2.2,bubble_coord]
    simp

/-- Continuous fields on the reference simplex are Bochner integrable. -/
theorem on_reference {E : Type*} [NormedAddCommGroup E] {F : Plane → E}
    (hF : Continuous F) : IntegrableOn F (interior reference) :=
  (hF.continuousOn.integrableOn_compact compact_reference).mono_set interior_subset

end Raviart

end CNSAV.Domain
