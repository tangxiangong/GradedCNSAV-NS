import CNSAV.StripAverages

/-! The fractional cost of one comparison at the matching separation scale. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace BoundaryStrip
variable {B : Radii Ω} {r t d s K : ℝ} {N i j : ℕ}
    {x y z : Plane}
variable {g : Plane → ℝ} {E : Type*} [NormedAddCommGroup E]
    {f : Plane → E} {R : ℝ}

/-- The interior fractional seminorm density restricted to one annulus. -/
noncomputable def layer (B : Radii Ω) (K d r : ℝ) (f : Plane → E) :=
  (annulus B K d).indicator (differences r f)

/-- The layer has nonnegative values even on the diagonal. -/
theorem layer_nonneg (B : Radii Ω) (K d r : ℝ) (f : Plane → E) (p : Plane × Plane) :
    0 ≤ layer B K d r f p :=
  indicator_nonneg (fun _ _ => by unfold differences; positivity) _

/-- Integrating an annular density over one point with the polygon measure. -/
noncomputable def slice (B : Radii Ω) (K d r : ℝ) (f : Plane → E) (x : Plane) :=
  ∫ y, layer B K d r f (x,y) ∂area Ω

/-- Coefficient for the change from averaging positions to fractional
energy. Its dependence on the fixed ratio is allowed. -/
noncomputable def cost (B : Radii Ω) (K r : ℝ) := 2*(B.a*K)^(2+2*r)

/-- Control of the original mass by a single moved mass and the
fractional density between the two points of the annulus. -/
theorem annulus_bound (hr : 0 < r) (hk : 0 < K) (ht : 0 < t)
    (h : (x,y) ∈ annulus B K (K*t)) (f : Plane → E) :
    ‖f x‖^2 ≤ 2*‖f y‖^2 + 2*(B.a*(K*t))^(2+2*r)*layer B K (K*t) r f (x,y) := by
  have ha := B.pos
  have hp : 0 < dist x y := (by positivity : 0 < B.a*(K*t)/K).trans h.1
  have he := Real.rpow_le_rpow dist_nonneg (show dist x y ≤ B.a*(K*t) from h.2)
    (by positivity : 0 ≤ 2+2*r)
  rw [layer,indicator_of_mem h,differences]
  dsimp only
  rw [← dist_eq_norm x y]
  have hd : ‖f x-f y‖^2 ≤ (B.a*(K*t))^(2+2*r)*(‖f x-f y‖^2/dist x y^(2+2*r)) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm (‖f x-f y‖^2)]
    exact mul_le_mul_of_nonneg_right he (sq_nonneg _)
  linarith only [hd,pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_sub_add (f x) (f y)) 2,
    sq_nonneg (‖f x-f y‖-‖f y‖)]

/-- Symmetry of the two descriptions of a convex interpolation point. -/
theorem exchange (t : ℝ) (x z : Plane) : zoom z (1-t) x=zoom x t z := by
  unfold zoom
  module

/-- The radial power left after the change of variables is exactly
the square of t to order r. -/
theorem Parameters.scaling (a : Parameters B r K N) (ht : 0 < t) (hk : K*t ≤ 1)
    (hi : i < N) :
    2*(B.a*(K*t))^(2+2*r)*(amount t i)⁻¹^2 ≤ cost B K r*t^(2*r) := by
  have ha := B.pos
  have hK := zero_lt_one.trans a.one
  have he : t ≤ amount t i := by linarith [(a.amount_bounds ht hk hi).1]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr (ht.le.trans he))
    (show (amount t i)⁻¹ ≤ t⁻¹ by simpa only [one_div] using one_div_le_one_div_of_le ht he) 2)
      (by positivity : 0 ≤ 2*(B.a*(K*t))^(2+2*r))).trans_eq ?_
  unfold cost
  rw [← mul_assoc B.a,Real.mul_rpow (by positivity) ht.le,
    Real.rpow_add ht 2 (2*r),Real.rpow_two]
  field_simp

end BoundaryStrip

end CNSAV.Domain
