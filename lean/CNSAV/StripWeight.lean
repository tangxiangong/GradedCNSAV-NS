import CNSAV.StripSum

/-! A nonnegative majorant for interactions across the boundary at one prescribed length. -/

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

/-- Area of a ball, factored relative to the fixed interior radius. -/
theorem ball_area (B : Radii Ω) (x : Plane) (ht : 0 < t) :
    volume.real (ball x (B.a*t)) = t^2*size B := by
  unfold size
  rw [mul_comm B.a,Measure.addHaar_real_ball_center volume B.center,measureReal_def,
    Measure.addHaar_ball_mul_of_pos volume x ht B.a,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  simp [Plane,finrank_euclideanSpace,measureReal_def]

/-- The inverse-power weight for pairs at distances at least a t/K. -/
noncomputable def factor (B : Radii Ω) (K r : ℝ) :=
  ((B.a/K)^(2+2*r))⁻¹

/-- A majorant on the strip of width a t and the ball of radius a t
about the first point. No characteristic function of the exterior
is needed for this upper bound. -/
noncomputable def envelope (B : Radii Ω) (K r t : ℝ) (f : Plane → E)
    (p : Plane × Plane) :=
  (ball p.1 (B.a*t)).indicator
    (fun _ => factor B K r/t^(2+2*r)*(strip B t).indicator (fun x => ‖f x‖^2) p.1) p.2

/-- Nonnegativity of the annular majorant. -/
theorem envelope_nonneg (B : Radii Ω) (hk : 0 < K) (r : ℝ) (ht : 0 < t)
    (f : Plane → E) (p : Plane × Plane) : 0 ≤ envelope B K r t f p := by
  have ha := B.pos
  apply indicator_nonneg
  intro _ _
  apply mul_nonneg (by unfold factor; positivity)
  exact indicator_nonneg (fun _ _ => sq_nonneg _) _

/-- Every pair with the second point outside and the first inside
is covered as soon as its distance lies in this half-open annulus. -/
theorem exterior_le (hr : 0 < r) (hk : 0 < K) (ht : 0 < t)
    (hx : x ∈ Ω.region) (hy : y ∉ Ω.region) (hf : f y=0)
    (hp : dist x y ∈ Ico (B.a*t/K) (B.a*t)) :
    differences r f (x,y) ≤ envelope B K r t f (x,y) := by
  have ha := B.pos
  have hb : y ∈ ball x (B.a*t) := mem_ball.mpr ((dist_comm _ _).trans_lt hp.2)
  have hs := in_strip.mpr ⟨hx,y,hy,hp.2⟩
  unfold differences envelope
  dsimp only
  rw [indicator_of_mem hb,indicator_of_mem hs,hf,sub_zero,← dist_eq_norm x y,
    div_eq_inv_mul,factor,div_eq_mul_inv,← mul_inv,
    ← Real.mul_rpow (by positivity) ht.le,show B.a/K*t=B.a*t/K by ring]
  have hu := one_div_le_one_div_of_le (by positivity : 0 < (B.a*t/K)^(2+2*r))
    (Real.rpow_le_rpow (by positivity) hp.1 (by positivity))
  rw [one_div,one_div] at hu
  exact mul_le_mul_of_nonneg_right hu (sq_nonneg _)

end BoundaryStrip

end CNSAV.Domain
