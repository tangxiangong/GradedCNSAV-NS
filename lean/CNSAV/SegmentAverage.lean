import CNSAV.LocalSegment
import CNSAV.SegmentIntegral

/-! Average of a nonnegative scalar along all segments of a fixed displacement that remain in the polygon. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Whole E} {G : Whole (Plane →L[ℝ] E)}
    {f : Plane → E} {g : Plane → Plane →L[ℝ] E}
    {B : Radii Ω} {x y z : Plane} {r s R M : ℝ}
namespace Increment
variable {φ : Plane → ℝ}

/-- Starting points for which both endpoints of a displacement z
belong to the polygon. -/
def overlap (Ω : Polygon) (z : Plane) : Set Plane :=
  Ω.region ∩ (fun x => x+z) ⁻¹' Ω.region

/-- Measurability of the overlap. -/
theorem overlap_meas (Ω : Polygon) (z : Plane) : MeasurableSet (overlap Ω z) :=
  Ω.isOpen.measurableSet.inter (Ω.isOpen.measurableSet.preimage (measurable_id.add_const _))

/-- Every intermediate point remains inside by convexity. -/
theorem inside (hx : x ∈ overlap Ω z) (hs : s ∈ Ioc (0:ℝ) 1) :
    x+s • z ∈ Ω.region := by
  rw [show x+s • z=(1-s) • x+s • (x+z) by module]
  exact Ω.convex hx.1 hx.2 (sub_nonneg.mpr hs.2) hs.1.le (sub_add_cancel _ _)

/-- A nonnegative scalar evaluated at any fixed intermediate point
has average no larger than the integral over the original polygon. -/
theorem slide (z : Plane) (hs : s ∈ Ioc (0:ℝ) 1)
    (hi : Integrable φ (area Ω)) (hp : ∀ x, 0 ≤ φ x) :
    (∫ x in overlap Ω z, φ (x+s • z)) ≤ ∫ x, φ x ∂area Ω := by
  have hj := IntegrableOn.integrable_indicator (μ := volume) (s := Ω.region) (f := φ)
    hi Ω.isOpen.measurableSet
  have h := (measurePreserving_add_right volume (s • z)).integrable_comp_of_integrable hj
  have he (x) : 0 ≤ Ω.region.indicator φ (x+s • z) := indicator_nonneg (fun _ _ => hp _) _
  have hh := integral_mono_measure (Measure.restrict_le_self (s := overlap Ω z))
    (Eventually.of_forall he) h
  refine le_trans (le_of_eq ?_) (hh.trans_eq ?_)
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem (overlap_meas Ω z)] with x hx
    exact (indicator_of_mem (inside hx hs) φ).symm
  · change (∫ x, Ω.region.indicator φ (x+s • z))=_
    rw [integral_add_right_eq_self,integral_indicator Ω.isOpen.measurableSet]
    rfl

/-- Integrability and bound for the average over the unit segment,
with respect to the varying domain of starting points. -/
theorem average (Ω : Polygon) (z : Plane) (hc : Continuous φ) (hp : ∀ x, 0 ≤ φ x) :
    IntegrableOn (fun x => ∫ t in Ioc (0:ℝ) 1, φ (x+t • z)) (overlap Ω z) ∧
    (∫ x in overlap Ω z, ∫ t in Ioc (0:ℝ) 1, φ (x+t • z)) ≤ ∫ x, φ x ∂area Ω := by
  let F (p : Plane × ℝ) := φ (p.1+p.2 • z)
  have hf : Continuous F := hc.comp (show Continuous (fun p : Plane × ℝ => p.1+p.2 • z) by
    fun_prop)
  have hi : Integrable F ((volume.restrict (overlap Ω z)).prod
      (volume.restrict (Ioc (0:ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact (hf.continuousOn.integrableOn_compact ((compact_closure Ω).prod
      (isCompact_Icc (a := (0:ℝ)) (b := 1)))).mono_set
      (prod_mono (fun _ h => subset_closure h.1) Ioc_subset_Icc_self)
  refine ⟨hi.integral_prod_left,?_⟩
  rw [integral_integral_swap (f := fun x t => φ (x+t • z)) hi]
  refine (setIntegral_mono_on hi.integral_prod_right
    (integrableOn_const (C := ∫ x, φ x ∂area Ω) (by simp)) measurableSet_Ioc
    (fun _ ht => slide z ht (area_integrable Ω hc) hp)).trans_eq ?_
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le zero_le_one]
  ring

end Increment

end CNSAV.Domain
