import CNSAV.StripPoint
import CNSAV.StripEnergy

/-! Reduction of the weighted boundary mass on one thin strip to a larger strip and a single interior shell. -/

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

/-- The integrated comparison before absorption. All constants and
the number of comparisons are independent of the strip thickness. -/
theorem Parameters.recurrence (a : Parameters B r K N) (hr : 0 < r)
    (ht : 0 < t) (hk : K*t ≤ 1) (hf : Measurable f) (hm : Integrable (fun x => ‖f x‖^2))
    (hj : Integrable (differences r f) ((area Ω).prod (area Ω))) :
    N*(size B*mass B t f) ≤ 8*size B*mass B (K*t) f +
      N*(cost B K r*t^(2*r)*shell B K (K*t) r f) := by
  let g := fun z => ‖f z‖^2
  let D := cost B K r*t^(2*r)
  let U := fun x => ∑ i ∈ Finset.range N, moved B t g i x
  let S := slice B K (K*t) r f
  have mg : StronglyMeasurable g := hf.stronglyMeasurable.norm.pow _
  have pg : ∀ x, 0 ≤ g x := fun _ => sq_nonneg _
  have hu : IntegrableOn U (strip B t) :=
    integrable_finset_sum _ fun _ hi => a.moved_finite ht hk mg hm pg (Finset.mem_range.mp hi)
  have hi : Integrable (layer B K (K*t) r f) ((area Ω).prod (area Ω)) :=
    hj.indicator (annulus_measurable _ _ _)
  obtain ⟨hs,hb⟩ := slice_bound B t hi
  have hsub : volume.restrict (strip B t) ≤ area Ω := Measure.restrict_mono
    (show strip B t ⊆ Ω.region from inter_subset_left) le_rfl
  have h : ∀ᵐ x ∂volume.restrict (strip B t),
      (N:ℝ)*(size B*g x) ≤ 2*U x+(N:ℝ)*(D*S x) := by
    filter_upwards [ae_restrict_mem (open_strip B t).measurableSet,
      ae_mono hsub hi.prod_right_ae] with x hx h₁
    have he := Finset.sum_le_sum (s := Finset.range N)
      (fun i h => a.point hr ht hk (Finset.mem_range.mp h) hx hf hm h₁)
    rw [Finset.sum_add_distrib] at he
    unfold U
    rw [Finset.mul_sum]
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using he
  have h₀ : IntegrableOn g (strip B t) := hm.integrableOn
  have he := integral_mono_ae ((h₀.const_mul (size B)).const_mul (N:ℝ))
    ((hu.const_mul 2).add ((hs.const_mul D).const_mul (N:ℝ))) h
  simp only [Pi.add_apply] at he
  rw [integral_const_mul,integral_const_mul,
    integral_add (hu.const_mul 2) ((hs.const_mul D).const_mul (N:ℝ)),integral_const_mul,
    integral_const_mul,integral_const_mul] at he
  have ha := B.pos
  have hK := zero_lt_one.trans a.one
  have hd : 0 ≤ D := by unfold D cost; positivity
  exact he.trans (add_le_add
    ((mul_le_mul_of_nonneg_left (a.averaged ht hk mg hm pg) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
      (by unfold g mass; ring))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hd) (by positivity)))

end BoundaryStrip

end CNSAV.Domain
