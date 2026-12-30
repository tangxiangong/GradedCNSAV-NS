import CNSAV.InteriorTranslation

/-! Planar change of variables for an integrable majorant of the first-difference cost. -/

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
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
open BoundaryStrip

omit [NormedSpace ℝ E] in
/-- It suffices to integrate any majorant of the integral on each
displacement slice. Both the integrability and the value are controlled. -/
theorem pair_majorant {J : Plane → ℝ} (hmf : Measurable f) (hi : Integrable J)
    (hz : ∀ z : Plane, Integrable (fun x => pair Ω r f (x,z+x)) ∧
      (∫ x, pair Ω r f (x,z+x)) ≤ J z) :
    Integrable (differences r f) ((area Ω).prod (area Ω)) ∧
      interiorEnergy Ω r f ≤ ∫ z, J z := by
  let F := pair Ω r f
  let T := fun p : Plane × Plane => (p.2,p.1+p.2)
  have ht : MeasurePreserving T (volume.prod volume) (volume.prod volume) :=
    measurePreserving_prod_add_swap_right _ _
  have hf : StronglyMeasurable F :=
    ((differences_measurable hmf r).indicator
      (Ω.isOpen.measurableSet.prod Ω.isOpen.measurableSet)).stronglyMeasurable
  have hp (z x : Plane) : 0 ≤ F (x,z+x) :=
    indicator_nonneg (fun _ _ => nonneg _ _ _) _
  have hm := hf.comp_measurable ht.measurable
  have hj : Integrable (F ∘ T) (volume.prod volume) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall fun z => (hz z).1,?_⟩
    apply Integrable.mono' hi hm.norm.integral_prod_right'.aestronglyMeasurable
    filter_upwards with z
    change ‖∫ x, ‖F (x,z+x)‖‖ ≤ _
    simp only [Real.norm_of_nonneg (hp z _)]
    rw [Real.norm_of_nonneg (integral_nonneg (hp z))]
    exact (hz z).2
  have ha : Integrable F (volume.prod volume) := by
    have h := (integrable_map_measure hf.aestronglyMeasurable ht.measurable.aemeasurable).mpr hj
    rwa [ht.map_eq] at h
  have he : (∫ p, F p ∂volume.prod volume) ≤ (∫ z, J z) := by
    have h := integral_map (μ := volume.prod volume) ht.measurable.aemeasurable hf.aestronglyMeasurable
    rw [ht.map_eq] at h
    rw [h]
    change (∫ p, (F ∘ T) p ∂volume.prod volume) ≤ _
    rw [integral_prod _ hj]
    exact integral_mono hj.integral_prod_left hi fun z => (hz z).2
  unfold F pair at ha he
  have hs := Ω.isOpen.measurableSet.prod Ω.isOpen.measurableSet
  rw [integrable_indicator_iff hs] at ha
  rw [integral_indicator hs] at he
  rw [interiorEnergy,area,Measure.prod_restrict]
  exact ⟨ha,he⟩

end Increment

end CNSAV.Domain
