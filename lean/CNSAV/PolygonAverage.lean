import CNSAV.PolygonProfile
import CNSAV.ModulusDerivatives

/-! Pointwise signed averages supported on a disk inside the polygon. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace Upper
variable {r s d M C : ℝ} {p t : Plane} {k : Plane → ℝ} {x y : Whole Plane}
variable {B : Radii Ω} {u v : Velocity Ω} {z w : Plane} {j : Fin 2}

/-- Zero-extended majorant for the error at one fixed center. -/
noncomputable def cap (u : Velocity Ω) (d : ℝ) (z : Plane) :=
  (closedBall z d ∩ Ω.region).indicator (fun w => ‖u z-u w‖^2)

/-- The cap majorant has exactly the intrinsic integral. -/
theorem cap_integral (u : Velocity Ω) (d : ℝ) (z : Plane) :
    Integrable (cap u d z) ∧ (∫ w, cap u d z w)=nearby u d z := by
  have h : MeasurableSet (closedBall z d ∩ Ω.region) :=
    measurableSet_closedBall.inter Ω.isOpen.measurableSet
  unfold cap nearby area
  rw [integrable_indicator_iff h,integral_indicator h,
    Measure.restrict_restrict measurableSet_closedBall]
  have hi : IntegrableOn (fun w => ‖u z-u w‖^2) Ω.region := fixed_center u z
  exact ⟨hi.mono_set inter_subset_right,rfl⟩

/-- Estimate of a signed mollification error at the point `z` with
convolution center `t`. Only the support lies in the intrinsic domain. -/
theorem cap_bound (a : Kernel k) (u : Velocity Ω) (hm : 0 ≤ M) (hb : ∀ p, ‖k p‖ ≤ M)
    (hs : ∀ w, k (t-w) ≠ 0 → w ∈ closedBall z d ∩ Ω.region) :
    ‖(∫ p, k p) • u z - convolve k (spread Ω Plane u) t‖^2 ≤
      weight k*(M*nearby u d z) := by
  let X := spread Ω Plane u
  let F (w : Plane) := u z-X w
  let K (w : Plane) := k (t-w)
  have ht : MeasurePreserving (fun w => t-w) volume volume := by
    simp only [sub_eq_add_neg]
    exact (measurePreserving_add_left volume t).comp (Measure.measurePreserving_neg volume)
  have hi : Integrable K := ht.integrable_comp_of_integrable a.integrable
  have hi' : Integrable (fun w => K w • F w) := by
    simp only [F,smul_sub]
    exact (hi.smul_const _).sub (a.integrable_swap X t)
  obtain ⟨hc,he⟩ := cap_integral u d z
  have hle : ∀ᵐ w ∂volume, ‖K w‖*‖F w‖^2 ≤ M*cap u d z w := by
    filter_upwards [spread_ae u] with w hw
    by_cases hn : k (t-w)=0
    · rw [show K w=0 from hn,norm_zero,zero_mul]
      exact mul_nonneg hm (indicator_nonneg (fun _ _ => sq_nonneg _) _)
    have h := hs w hn
    have hx : X w=u w := hw.trans (indicator_of_mem h.2 _)
    unfold F
    rw [cap,indicator_of_mem h,hx]
    exact mul_le_mul_of_nonneg_right (hb _) (sq_nonneg _)
  have hj : Integrable (fun w => ‖K w‖*‖F w‖^2) := by
    refine (hc.const_mul M).mono' (hi.1.norm.mul
      ((aestronglyMeasurable_const.sub (Lp.memLp X).1).norm.pow _)) ?_
    filter_upwards [hle] with w hw
    rwa [Real.norm_of_nonneg (by positivity)]
  have hu := weighted_square (u := F) hi hi' hj
  have h₁ : (∫ w, K w • F w)=(∫ p, k p) • u z - convolve k X t := by
    simp only [F,smul_sub]
    rw [integral_sub (hi.smul_const _) (a.integrable_swap X t),integral_smul_const,
      show (∫ w, K w)=(∫ p, k p) from integral_sub_left_eq_self k volume t,convolve_swap]
  rw [h₁,show (∫ w, ‖K w‖)=weight k from
    integral_sub_left_eq_self (fun p => ‖k p‖) volume t] at hu
  have hm' := integral_mono_ae hj (hc.const_mul M) hle
  rw [integral_const_mul,he] at hm'
  exact hu.trans (mul_le_mul_of_nonneg_left hm' (integral_nonneg fun _ => norm_nonneg _))

end Upper

end CNSAV.Domain
