import CNSAV.SegmentIntegral

/-! Exact cancellation of the inverse area factor in the mean squared Taylor remainder. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {x y z c : Plane} {φ : Plane → ℝ} {f : Plane → Plane}
    {s t a C : ℝ} {p q : Scalar Ω} {u v : Velocity Ω} {B : Radii Ω}
namespace Taylor

/-- Integrability on the segment product before a change of order. -/
theorem radial_integrable (Ω : Polygon) (y : Plane) (hφ : Continuous φ) :
    Integrable (Function.uncurry (fun x (t : ℝ) => t^2*φ (zoom y t x)))
      ((area Ω).prod (volume.restrict (Ioc (0:ℝ) 1))) := by
  have hc : Continuous (Function.uncurry (fun x (t : ℝ) => t^2*φ (zoom y t x))) := by
    unfold Function.uncurry zoom
    fun_prop
  rw [area,Measure.prod_restrict]
  exact (hc.continuousOn.integrableOn_compact ((compact_closure Ω).prod isCompact_Icc))
    |>.mono_set (prod_mono subset_closure Ioc_subset_Icc_self)

/-- Fubini and the compensation t² for the inverse Jacobian t⁻².
The estimate includes a center y on any vertex of the polygon. -/
theorem radial (hy : y ∈ closure Ω.region) (hφ : Continuous φ) (hp : ∀ x, 0 ≤ φ x) :
    (∫ x, ∫ t in Ioc (0:ℝ) 1, t^2*φ (zoom y t x) ∂volume ∂area Ω) ≤
      ∫ x, φ x ∂area Ω := by
  let F := fun x (t : ℝ) => t^2*φ (zoom y t x)
  have hi := radial_integrable Ω y hφ
  rw [integral_integral_swap (f := F) hi]
  have hb (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
      (∫ x, F x t ∂area Ω) ≤ ∫ x, φ x ∂area Ω := by
    unfold F
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (zoom_jacobian hy ht hφ hp) (sq_nonneg _)).trans_eq
      (by rw [← mul_assoc,← mul_pow,mul_inv_cancel₀ ht.1.ne',one_pow,one_mul])
  have hm := integral_mono_ae hi.integral_prod_right (integrable_const
    (∫ x, φ x ∂area Ω)) ((ae_restrict_mem measurableSet_Ioc).mono hb)
  simpa only [setIntegral_const,Real.volume_real_Ioc_of_le zero_le_one,sub_zero,
    one_smul] using hm

end Taylor

end CNSAV.Domain
