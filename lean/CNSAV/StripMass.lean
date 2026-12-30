import CNSAV.StripSeparation

/-! A uniform bound on the sum of the masses transported into disjoint interior bands. -/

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

/-- Pullback by any positive homothety preserves integrability. -/
theorem zoom_finite (z : Plane) (hp : 0 < s) (hi : Integrable g) :
    Integrable (fun x => g (zoom z s x)) := by
  have h : Integrable g (Measure.map (zoom z s) volume) := by
    rw [zoom_map z hp]
    exact hi.smul_measure ENNReal.ofReal_ne_top
  exact h.comp_measurable (zoom_meas z s)

/-- The transported integral on the thin strip is the integral on
the corresponding band multiplied by the inverse area Jacobian. -/
theorem band_integral (B : Radii Ω) (z : Plane) (hp : 0 < 1-amount t i)
    (hm : StronglyMeasurable g) :
    (∫ x in strip B t, g (zoom z (1-amount t i) x)) =
      (1-amount t i)⁻¹^2*(∫ y in band B t z i, g y) := by
  have h := zoom_integral z hp (hm.indicator (measurable_band B t z i))
  rw [smul_eq_mul,integral_indicator (measurable_band B t z i)] at h
  rw [← integral_indicator (open_strip B t).measurableSet,← h]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have he : zoom z (1-amount t i) x ∈ band B t z i ↔ x ∈ strip B t := by
    simp only [band,mem_preimage,zoom_inverse z hp]
  dsimp only
  by_cases hx : x ∈ strip B t
  · rw [indicator_of_mem hx,indicator_of_mem (he.mpr hx)]
  · rw [indicator_of_notMem hx,indicator_of_notMem (mt he.mp hx)]

/-- Summing the moved masses first costs a single factor four,
independent of the number N of comparisons. -/
theorem Parameters.transport (a : Parameters B r K N) (ht : 0 < t) (hk : K*t ≤ 1)
    (hz : z ∈ ball B.center B.a) (hm : StronglyMeasurable g) (hi : Integrable g)
    (hp : ∀ x, 0 ≤ g x) :
    (∑ i ∈ Finset.range N, ∫ x in strip B t, g (zoom z (1-amount t i) x)) ≤
      4*∫ y in strip B (K*t), g y := by
  have hsub : (⋃ i ∈ Finset.range N, band B t z i) ⊆ strip B (K*t) :=
    iUnion₂_subset fun i h => a.band_subset ht hk (Finset.mem_range.mp h) hz
  have h := setIntegral_mono_set (s := ⋃ i ∈ Finset.range N, band B t z i)
    (hi.integrableOn (s := strip B (K*t)))
    (Eventually.of_forall hp) (Eventually.of_forall hsub)
  rw [integral_biUnion_finset _ (fun i _ => measurable_band B t z i)
    (a.disjoint ht hk hz) (fun _ _ => hi.integrableOn)] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 4))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro i h
  have hu := (a.amount_bounds ht hk (Finset.mem_range.mp h)).2.2
  have hv : 0 < 1-amount t i := by linarith
  rw [band_integral B z hv hm]
  have hb : (1-amount t i)⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hv).mpr (by linarith)
  exact mul_le_mul_of_nonneg_right (by nlinarith [inv_pos.mpr hv]) (integral_nonneg hp)

end BoundaryStrip

end CNSAV.Domain
