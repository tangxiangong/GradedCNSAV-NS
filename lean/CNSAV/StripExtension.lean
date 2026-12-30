import CNSAV.StripControl

/-! The subcritical extension-by-zero theorem on a polygon in the intrinsic double integral norm. -/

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
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- The first orientation of the exterior interaction is integrable.
The proof passes to a limit only after estimating the partial sums. -/
theorem Parameters.cross_integral (a : Parameters B r K N) (hr : 0 < r)
    (hf : Measurable f) (hz : ∀ x ∉ Ω.region, f x=0)
    (hm : Integrable (fun x => ‖f x‖^2))
    (hi : Integrable (differences r f) ((area Ω).prod (area Ω))) :
    Integrable (cross Ω r f) ∧
      (∫ p, cross Ω r f p) ≤ bound B K r*(massSq f+interiorEnergy Ω r f) := by
  have hk := zero_lt_one.trans a.one
  have h₀ := Ω.isOpen.measurableSet
  have hu : AEStronglyMeasurable (cross Ω r f) volume :=
    ((differences_measurable hf r).indicator (h₀.prod h₀.compl)).aestronglyMeasurable
  have hb (j) := envelope_integral B hk r (scale_bounds a.one j).1 hf.stronglyMeasurable hm
  have he (j : ℕ) := envelope_integral B hk r (pow_pos hk (j+1)) hf.stronglyMeasurable hm
  refine integral_by_cover (F := fun j p => envelope B K r (length K j) f p +
      envelope B K r (K^(j+1)) f p)
    (mul_nonneg (bound_nonneg B a.one hr) (add_nonneg (massSq_nonneg f)
      (integral_nonneg (nonneg r f)))) hu
    (fun _ => indicator_nonneg (fun _ _ => nonneg _ _ _) _)
    (fun j => (hb j).1.add (he j).1)
    (fun j p => add_nonneg (envelope_nonneg B hk r (scale_bounds a.one j).1 _ p)
      (envelope_nonneg B hk r (pow_pos hk (j+1)) _ p)) ?_ (cross_point B a.one hr hz)
  intro n
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) (a.sum hr hf hm hi n)
  intro j _
  rw [integral_add (hb j).1 (he j).1,(hb j).2,(he j).2]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private theorem split_pairs (r : ℝ) (hz : ∀ x ∉ Ω.region, f x=0) :
    differences r f = (Ω.region ×ˢ Ω.region).indicator (differences r f) +
      cross Ω r f + (cross Ω r f) ∘ Prod.swap := by
  funext ⟨x,y⟩
  have hs : differences r f (y,x) = differences r f (x,y) := by
    simp only [differences,norm_sub_rev (f y) (f x),norm_sub_rev y x]
  by_cases hx : x ∈ Ω.region <;> by_cases hy : y ∈ Ω.region <;>
    simp [cross,indicator,hx,hy,hs]
  simp [differences,hz x hx,hz y hy]

/-- The whole-plane bound holds for scalar, vector or tensor fields.
The coefficient precedes the field, and only the intrinsic fractional
energy on the polygon and the mass enter the estimate. -/
theorem extension (Ω : Polygon) (hr : r ∈ Ioo (0:ℝ) (1/2)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ f : Plane → E, Measurable f → (∀ x ∉ Ω.region, f x=0) →
      Integrable (fun x => ‖f x‖^2) →
      Integrable (differences r f) ((area Ω).prod (area Ω)) →
      Integrable (differences r f) ∧
        seminormSq r f ≤ C*(massSq f+interiorEnergy Ω r f) := by
  obtain ⟨B⟩ := Ω.radii
  obtain ⟨K,N,a⟩ := parameters B hr
  have hb := bound_nonneg B a.one hr.1
  refine ⟨1+2*bound B K r,by linarith,?_⟩
  intro f hf hz hm hi
  obtain ⟨hc,he⟩ := a.cross_integral hr.1 hf hz hm hi
  have hd : Integrable ((cross Ω r f) ∘ Prod.swap) :=
    Integrable.swap (μ := volume) (ν := volume) hc
  have hi' := hi
  rw [area,Measure.prod_restrict,← Measure.volume_eq_prod] at hi'
  have hi₀ := IntegrableOn.integrable_indicator (μ := volume)
    (f := differences r f) (s := Ω.region ×ˢ Ω.region) hi'
      (Ω.isOpen.measurableSet.prod Ω.isOpen.measurableSet)
  refine ⟨by rw [split_pairs r hz]; exact (hi₀.add hc).add hd,?_⟩
  unfold seminormSq
  rw [split_pairs r hz,integral_add' (hi₀.add hc) hd,integral_add' hi₀ hc,
    integral_indicator (Ω.isOpen.measurableSet.prod Ω.isOpen.measurableSet)]
  have he' : (∫ p, (cross Ω r f ∘ Prod.swap) p) = ∫ p, cross Ω r f p :=
    integral_prod_swap (μ := volume) (ν := volume) _
  have ht : (∫ p in Ω.region ×ˢ Ω.region, differences r f p)=interiorEnergy Ω r f := by
    rw [interiorEnergy,area,Measure.prod_restrict,← Measure.volume_eq_prod]
  rw [he',ht]
  linarith only [he,massSq_nonneg f]

end BoundaryStrip

end CNSAV.Domain
