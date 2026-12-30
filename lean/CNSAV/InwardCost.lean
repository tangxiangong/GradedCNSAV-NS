import CNSAV.InwardMass

/-! Derivative cancellation and mass error at the interior sampling radius. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace Upper
variable {r s d M C : ℝ} {p t : Plane} {k : Plane → ℝ} {x y : Whole Plane}
variable {B : Radii Ω} {u v : Velocity Ω} {z w : Plane} {j : Fin 2}

/-- Positive physical radius for the localized trial. -/
theorem radius_pos (B : Radii Ω) (hd : d ∈ Ioc (0:ℝ) 1) :
    0 < B.a*(d/length B) := mul_pos B.pos (amount B hd).1

/-- The mass error is bounded by the square differences at distance
at most `d`, divided by the area scale. -/
theorem trial_bound (B : Radii Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℝ, ∀ hd : d ∈ Ioc (0:ℝ) 1, ∀ u : Velocity Ω,
      ‖u-trial B (d/length B) (scaled_density (radius_pos B hd)).toKernel u‖^2 ≤
        C*(d⁻¹^2*pairs u d) := by
  obtain ⟨M,hM,h⟩ := density_bound
  have ha := B.pos
  have hl := length_pos B
  refine ⟨(length B/B.a)^2*M,by positivity,?_⟩
  intro d hd u
  let s := B.a*(d/length B)
  have hs := radius_pos B hd
  have hb (p : Plane) : ‖scaledDensity s p‖ ≤ s⁻¹^2*M := by
    rw [scaledDensity,Pi.smul_apply,norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (h _) (sq_nonneg _)
  have he := trial_error B hd (scaled_density hs).toKernel u
    (mul_nonneg (sq_nonneg _) hM) hb (scaled_density hs).radius
  rw [(scaled_density hs).unit,one_smul,(scaled_density hs).weight_one,one_mul] at he
  refine he.trans_eq ?_
  have hp := hd.1
  unfold s
  field_simp

/-- After multiplication by the squared trial scale, the same disk
cost bounds a directional derivative. No boundary jump occurs. -/
theorem trial_slope (B : Radii Ω) (t : Plane) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℝ, ∀ hd : d ∈ Ioc (0:ℝ) 1, ∀ u : Velocity Ω,
      d^2*‖trial B (d/length B) ((scaled_density (radius_pos B hd)).along t) u‖^2 ≤
        C*(d⁻¹^2*pairs u d) := by
  let k := fun p => fderiv ℝ density p t
  have a := unit_density.along t
  obtain ⟨M,h⟩ := a.compact.exists_bound_of_continuous a.smooth.continuous
  have hM := (norm_nonneg _).trans (h 0)
  have hw : 0 ≤ weight k := integral_nonneg fun _ => norm_nonneg _
  have ha := B.pos
  have hl := length_pos B
  refine ⟨(length B/B.a)^4*(weight k*M),by positivity,?_⟩
  intro d hd u
  let s := B.a*(d/length B)
  have hs : 0 < s := radius_pos B hd
  have hb (p : Plane) : ‖fderiv ℝ (scaledDensity s) p t‖ ≤ s⁻¹^3*M := by
    rw [scaled_derivative,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ s⁻¹^3)]
    exact mul_le_mul_of_nonneg_left (h _) (by positivity)
  have he := trial_error B hd ((scaled_density hs).along t) u (by positivity : 0 ≤ s⁻¹^3*M)
    hb (derivative_support (scaled_density hs) t)
  rw [zero_integral (scaled_density hs).toKernel t,zero_smul,zero_sub,norm_neg,scaled_weight hs] at he
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg d)).trans_eq ?_
  have hp := hd.1
  unfold k s
  field_simp

end Upper

end CNSAV.Domain
