import CNSAV.TaylorRadial
import CNSAV.TaylorSegment

/-! Second-order mean approximation at each vertex, with the unscaled local Hessian integral. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Whole E} {G : Whole (Plane →L[ℝ] E)}
    {f : Plane → E} {g : Plane → Plane →L[ℝ] E}
    {B : Radii Ω} {x y z : Plane} {r s R M : ℝ}
variable {H : Whole (Plane →L[ℝ] Plane →L[ℝ] E)} {h : ℝ} {T : Triangle}
namespace Taylor

/-- The mean squared error of prediction at a fixed point in the
closed polygon costs the fourth power of the diameter. -/
theorem smooth [CompleteSpace E] (hf : ContDiff ℝ ∞ f) (hy : y ∈ closure Ω.region) :
    Integrable (fun x => ‖remainder f (fderiv ℝ f) y x‖^2) (area Ω) ∧
    (∫ x, ‖remainder f (fderiv ℝ f) y x‖^2 ∂area Ω) ≤
      (diam Ω.region)^4*∫ x, ‖fderiv ℝ (fderiv ℝ f) x‖^2 ∂area Ω := by
  have hc : Continuous (fun x => remainder f (fderiv ℝ f) y x) :=
    (continuous_const.sub hf.continuous).sub
      ((hf.continuous_fderiv (by simp)).clm_apply (continuous_const.sub continuous_id))
  have hi := area_integrable Ω (hc.norm.pow 2)
  let φ := fun z => ‖fderiv ℝ (fderiv ℝ f) z‖^2
  have hφ : Continuous φ := ((continuous_norm
    (E := Plane →L[ℝ] Plane →L[ℝ] E)).comp
      ((hf.fderiv_right (m := ∞) (by simp)).continuous_fderiv (by simp))).pow _
  have hj := (radial_integrable Ω y hφ).integral_prod_left.const_mul ((diam Ω.region)^4)
  refine ⟨hi,(integral_mono_ae hi hj ?_).trans ?_⟩
  · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    have hd := dist_le_diam_of_mem Ω.bounded.closure (subset_closure hx) hy
    rw [dist_eq_norm,diam_closure] at hd
    exact (square hf y x).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hd _) (integral_nonneg fun _ =>
        mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (radial hy hφ (fun _ => sq_nonneg _)) (by positivity)

end Taylor

end CNSAV.Domain
