import CNSAV.StripWeight

/-! Exact evaluation of each boundary majorant by integration over the second point. -/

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

/-- Fiber integral of the majorant. The area cancels the dimension
in the singular kernel and leaves t to the power minus twice r. -/
theorem envelope_fiber (B : Radii Ω) (K r : ℝ) (ht : 0 < t) (f : Plane → E) (x : Plane) :
    Integrable (fun y => envelope B K r t f (x,y)) ∧
    (∫ y, envelope B K r t f (x,y)) =
      size B*factor B K r/t^(2*r)*(strip B t).indicator (fun w => ‖f w‖^2) x := by
  have h : IntegrableOn (fun _ => factor B K r/t^(2+2*r)*
      (strip B t).indicator (fun w => ‖f w‖^2) x) (ball x (B.a*t)) volume :=
    integrableOn_const measure_ball_lt_top.ne
  refine ⟨h.integrable_indicator measurableSet_ball,?_⟩
  simp only [envelope]
  rw [integral_indicator measurableSet_ball,setIntegral_const,smul_eq_mul,ball_area B x ht,
    Real.rpow_add ht 2 (2*r),Real.rpow_two]
  field_simp

/-- The integral and absolute integrability on the whole product
follow from the exact fiber identity, with no regularity of the
field beyond the mass and measurability assumptions. -/
theorem envelope_integral (B : Radii Ω) (hk : 0 < K) (r : ℝ) (ht : 0 < t)
    (hf : StronglyMeasurable f) (hm : Integrable (fun x => ‖f x‖^2)) :
    Integrable (envelope B K r t f) ∧
    (∫ p, envelope B K r t f p) = size B*factor B K r*weighted B r t f := by
  let U := {p : Plane × Plane | dist p.2 p.1 < B.a*t}
  let g := (strip B t).indicator (fun w => ‖f w‖^2)
  let C := size B*factor B K r/t^(2*r)
  have hg : StronglyMeasurable g := (hf.norm.pow _).indicator (open_strip B t).measurableSet
  have hi : Integrable g := hm.indicator (open_strip B t).measurableSet
  have he : envelope B K r t f =
      U.indicator (fun p => factor B K r/t^(2+2*r)*g p.1) := by
    funext p
    by_cases h : p.2 ∈ ball p.1 (B.a*t)
    · rw [indicator_of_mem (show p ∈ U from h),envelope,indicator_of_mem h]
    · rw [indicator_of_notMem (show p ∉ U from h),envelope,indicator_of_notMem h]
  have hU : MeasurableSet U := measurableSet_lt (measurable_snd.dist measurable_fst)
    measurable_const
  have hu : StronglyMeasurable (envelope B K r t f) := by
    rw [he]
    exact (stronglyMeasurable_const.mul (hg.comp_measurable measurable_fst)).indicator hU
  have h : Integrable (envelope B K r t f) := by
    rw [show (volume : Measure (Plane × Plane)) = volume.prod volume from rfl]
    apply (integrable_prod_iff hu.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall fun x => (envelope_fiber B K r ht f x).1,?_⟩
    refine (hi.const_mul C).congr (Eventually.of_forall fun x => ?_)
    simp only [Real.norm_of_nonneg (envelope_nonneg B hk r ht f _)]
    exact (envelope_fiber B K r ht f x).2.symm
  refine ⟨h,?_⟩
  rw [show (volume : Measure (Plane × Plane)) = volume.prod volume from rfl,integral_prod _ h]
  simp_rw [(envelope_fiber B K r ht f _).2]
  rw [integral_const_mul,integral_indicator (open_strip B t).measurableSet]
  unfold weighted mass
  ring

end BoundaryStrip

end CNSAV.Domain
