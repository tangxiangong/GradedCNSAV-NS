import CNSAV.BudgetShift

/-! Passing from any first-order splitting to the infimum over all high trials on the polygon. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric Scale
namespace Increment
variable {r d A C m : ℝ} {u v w : Velocity Ω} {j : Fin 2}
    {x y z : Plane} {f : Plane → Plane} {X Y : Whole Plane}

/-- Squared difference on the exact overlap of two translated copies
of the domain. Only the restriction of the zero extension is sampled. -/
noncomputable def motion (u : Velocity Ω) (z x : Plane) :=
  ‖spread Ω Plane u x-spread Ω Plane u (x+z)‖^2

/-- Integrability of the difference independent of the regularity order. -/
theorem motion_integrable (u : Velocity Ω) (z : Plane) : Integrable (motion u z) :=
  (rough _ _).1

/-- One decomposition controls the pointwise difference at almost every
initial point, taking the exceptional set of the far endpoint into account. -/
theorem motion_split (u w : Velocity Ω) (z : Plane) :
    ∀ᵐ x ∂volume, motion u z x ≤ 2*(motion (u-w) z x+motion w z x) := by
  have h : spread Ω Plane (u-w) =ᵐ[volume] spread Ω Plane u-spread Ω Plane w := by
    rw [map_sub]
    exact Lp.coeFn_sub _ _
  filter_upwards [h,(measurePreserving_add_right volume z).quasiMeasurePreserving.ae_eq h]
    with x hx hy
  let a := spread Ω Plane u x-spread Ω Plane u (x+z)
  let b := spread Ω Plane w x-spread Ω Plane w (x+z)
  have hl : ‖a‖ ≤ ‖a-b‖+‖b‖ := by
    simpa only [sub_add_cancel] using norm_add_le (a-b) b
  unfold motion
  simp only [Function.comp_apply] at hy
  rw [hx,hy,Pi.sub_apply,Pi.sub_apply,sub_sub_sub_comm]
  change ‖a‖^2 ≤ 2*(‖a-b‖^2+‖b‖^2)
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hl 2,sq_nonneg (‖a-b‖-‖b‖)]

/-- At length equal to the displacement, the overlap integral
is bounded by eight times the minimum splitting cost. -/
theorem motion_key (u : Velocity Ω) (z : Plane) (r : ℝ) :
    (∫ x in overlap Ω z, motion u z x) ≤ 8*(lowCouple (sobolev Ω r)).key u ‖z‖ := by
  apply (div_le_iff₀' (by norm_num : (0:ℝ)<8)).mp
  apply Couple.lower
  intro w hw
  have h₁ := (motion_integrable (u-w) z).integrableOn (s := overlap Ω z)
  have h₂ := (motion_integrable w z).integrableOn (s := overlap Ω z)
  have h₃ := (motion_integrable u z).integrableOn (s := overlap Ω z)
  have hi : IntegrableOn (fun x => motion (u-w) z x+motion w z x) (overlap Ω z) :=
    h₁.add h₂
  have he := integral_mono_ae h₃ (hi.const_mul 2) (ae_restrict_of_ae (motion_split u w z))
  rw [integral_const_mul,integral_add h₁ h₂] at he
  have ho : (∫ x in overlap Ω z, motion (u-w) z x) ≤ 4*‖u-w‖^2 := by
    refine (integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall fun _ => sq_nonneg _) (motion_integrable _ _)).trans ?_
    have hb := (rough (spread Ω Plane (u-w)) z).2
    rwa [LinearIsometry.norm_map] at hb
  have ht : (∫ x in overlap Ω z, motion w z x) ≤ ‖z‖^2*firstNorm w^2 := smooth_part hw z
  change _ ≤ ‖u-w‖^2+‖z‖^2*firstNorm w^2
  linarith only [he,ho,ht,mul_nonneg (sq_nonneg ‖z‖) (sq_nonneg (firstNorm w))]

end Increment

end CNSAV.Domain
