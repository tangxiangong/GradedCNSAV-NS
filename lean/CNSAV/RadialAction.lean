import CNSAV.ScaledGradient
import CNSAV.TestLipschitz

/-! Evaluation of a weak gradient on the radius vector after expansion. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ} {hs : strong Ω ≤ bounded Ω}
variable {x y z : Whole Plane} {G H : Whole Tensor} {φ : Plane → ℝ} {f : Plane → Plane}
variable {c t : Plane} {s d : ℝ} {B : Radii Ω}

/-- The actual radius vector on the polygon belongs to L∞. -/
theorem radius_mem (B : Radii Ω) : MemLp (fun x => x-B.center) ⊤ (area Ω) := by
  apply memLp_top_of_bound (continuous_id.sub continuous_const).aestronglyMeasurable B.b
  filter_upwards [ae_restrict_mem (μ := volume) Ω.isOpen.measurableSet] with x hx
  simpa [Metric.mem_ball,dist_eq_norm] using (Metric.mem_ball.mp (B.outside hx)).le

/-- Action of the matrix-valued mass field on x-c, as a continuous
linear operator produced by the L∞ × L² Hölder map. -/
noncomputable def radial (B : Radii Ω) : MatrixField Ω →L[ℝ] Velocity Ω :=
  action.holderL (area Ω) ⊤ 2 2 ((radius_mem B).toLp _)

/-- Representative of the matrix action. -/
theorem radial_ae (B : Radii Ω) (g : MatrixField Ω) :
    radial B g =ᵐ[area Ω] fun x => multiply (x-B.center) (g x) := by
  refine (action.coeFn_holder (r := 2) ((radius_mem B).toLp _) g).trans ?_
  filter_upwards [(radius_mem B).coeFn_toLp] with x hx
  exact congrArg (fun y => multiply y (g x)) hx

/-- The norm costs only the fixed outer radius. -/
theorem radial_norm (B : Radii Ω) (g : MatrixField Ω) : ‖radial B g‖ ≤ B.b*‖g‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [radial_ae B g,ae_restrict_mem (μ := volume) Ω.isOpen.measurableSet]
    with t ht he
  rw [ht]
  have hh := Metric.mem_ball.mp (B.outside he)
  rw [dist_eq_norm] at hh
  exact (multiply_bound _ _).trans (mul_le_mul_of_nonneg_right hh.le (norm_nonneg _))

/-- Pull back the whole velocity and restrict to the physical polygon. -/
noncomputable def pull (B : Radii Ω) (s : ℝ) :=
  (localize Ω Plane).comp (scaleAt B.center s Plane)

/-- Evaluate the original, unscaled gradient at the expanded point. -/
noncomputable def tensorAt (B : Radii Ω) (s : ℝ) :=
  ((localize Ω Tensor).comp (scaleAt B.center s Tensor)).toLinearMap.comp wholeGradient

/-- The gradient evaluation is bounded for every expansion. -/
theorem tensorAt_norm (B : Radii Ω) (x : Whole Plane) (hp : 0 < s) (hsq : 1 ≤ s^2) :
    ‖tensorAt B s x‖ ≤ wholeFirst.size x := by
  have hi : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  refine (localize_le Ω (scaleAt B.center s Tensor (wholeGradient x))).trans ?_
  rw [scaleAt_norm B.center hp]
  exact (mul_le_of_le_one_left (norm_nonneg _) hi).trans
    (le_add_of_nonneg_left (norm_nonneg x))

end CNSAV.Domain
