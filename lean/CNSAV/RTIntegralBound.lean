import CNSAV.MassVariance
import CNSAV.RTReferenceField
import CNSAV.ReferenceExtension

/-! The square of a vector integral on a polygon is controlled by its area times the mass. -/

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

/-- Integral Cauchy inequality including the precise area factor for
a continuous field with values in any real normed space. -/
theorem integral_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : Polygon) {u : Plane → E} (hu : Continuous u) :
    ‖∫ x, u x ∂area Ω‖^2 ≤ (area Ω).real univ*(∫ x, ‖u x‖^2 ∂area Ω) := by
  let A := (area Ω).real univ
  let N := ∫ x, ‖u x‖ ∂area Ω
  have hi := area_integrable Ω hu.norm
  have hj := area_integrable Ω (hu.norm.pow 2)
  have e := integral_mono
    ((hi.const_mul (2*A*N)).sub (integrable_const (N^2)))
    (hj.const_mul (A^2)) (fun x => by
      simp only [Pi.sub_apply]
      nlinarith only [sq_nonneg (A*‖u x‖-N)])
  simp only [Pi.sub_apply] at e
  rw [integral_sub (hi.const_mul _) (integrable_const _),integral_const_mul,integral_const_mul,
    integral_const,smul_eq_mul] at e
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm u) 2).trans ?_
  apply le_of_mul_le_mul_left _ (area_positive Ω)
  unfold N A at e
  linarith only [e]

/-- Bound the vector of two constant cell moments on the fixed reference triangle. -/
theorem vector_moments (hf : Continuous f) :
    ‖∫ x in interior reference, f x‖^2 ≤
      (area simplex).real univ*(∫ x in interior reference, ‖f x‖^2) :=
  integral_bound simplex hf

end Raviart

end CNSAV.Domain
