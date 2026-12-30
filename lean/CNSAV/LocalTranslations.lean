import CNSAV.SegmentAverage
import CNSAV.InteriorDerivative
import CNSAV.EventuallyBoundedIntegral
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Mass translation estimates within a convex domain, with no boundary condition on the fields. -/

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
variable [CompleteSpace E]

/-- The fixed-displacement estimate on smooth functions, integrated
only on the overlap of the original and the translated domain. -/
theorem smooth (Ω : Polygon) (z : Plane) (hf : ContDiff ℝ ∞ f) :
    IntegrableOn (fun x => ‖f x-f (x+z)‖^2) (overlap Ω z) ∧
      (∫ x in overlap Ω z, ‖f x-f (x+z)‖^2) ≤
        ‖z‖^2 * ∫ x, ‖fderiv ℝ f x‖^2 ∂area Ω := by
  have hc : Continuous (fun x => ‖f x-f (x+z)‖^2) :=
    (hf.continuous.sub (hf.continuous.comp (continuous_id.add (continuous_const (y := z))))).norm.pow _
  have hi : IntegrableOn (fun x => ‖f x-f (x+z)‖^2) (overlap Ω z) :=
    IntegrableOn.mono_set (t := Ω.region) (μ := volume) (area_integrable Ω hc)
      (show overlap Ω z ⊆ Ω.region from inter_subset_left)
  obtain ⟨hg,hb⟩ := average Ω z ((hf.continuous_fderiv (by simp)).norm.pow 2)
    (fun _ => sq_nonneg _)
  refine ⟨hi,(integral_mono hi (hg.const_mul (‖z‖^2)) (fun x => segment_square hf x z)).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)

open InteriorZoom in
/-- A limit of contracted smooth fields gives the same translation
bound for a mass field with an interior weak derivative. -/
theorem from_weak (B : Radii Ω) (hd : WeakDerivative Ω.region X G) (z : Plane) :
    IntegrableOn (fun x => ‖X x-X (x+z)‖^2) (overlap Ω z) ∧
      (∫ x in overlap Ω z, ‖X x-X (x+z)‖^2) ≤ ‖z‖^2*‖G‖^2 := by
  let H := fun n => InteriorZoom.smooth B.center B.a n X
  obtain ⟨σ,_,hσ⟩ := (tendstoInMeasure_of_tendsto_Lp
    (samples_limit B.center B.pos X)).exists_seq_tendsto_ae
  have ht : ∀ᵐ x ∂volume, Tendsto (fun n => H (σ n) x) atTop (𝓝 (X x)) := by
    filter_upwards [hσ,ae_all_iff.mpr (fun n => samples_ae B.center B.pos n X)] with x hx he
    exact hx.congr' (Eventually.of_forall fun n => he (σ n))
  let F := fun n x => ‖H (σ n) x-H (σ n) (x+z)‖^2
  have h (n) := smooth Ω z (regular B.center B.pos (σ n) X)
  have hm := Lp.stronglyMeasurable X
  refine eventual_integral_bound (F := F) (by positivity)
    ((hm.sub (hm.comp_measurable (measurable_id.add_const z))).norm.pow _).aestronglyMeasurable
    (fun _ => sq_nonneg _) (fun n => (h n).1) (fun _ _ => sq_nonneg _) (fun n =>
      (h n).2.trans (mul_le_mul_of_nonneg_left (gradient_mass B hd (σ n)).2 (sq_nonneg _))) ?_
  filter_upwards [ae_restrict_of_ae ht,ae_restrict_of_ae
    ((measurePreserving_add_right volume z).quasiMeasurePreserving.ae ht)] with x hx hy
  exact (ENNReal.tendsto_ofReal ((hx.sub hy).norm.pow 2)).liminf_eq.ge

end Increment

end CNSAV.Domain
