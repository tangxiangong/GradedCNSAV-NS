import CNSAV.StripMass

/-! Averaging over the inner ball with the transported mass estimated before integrating in the center. -/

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

/-- Area of the ball of allowed averaging centers. -/
noncomputable def size (B : Radii Ω) := volume.real (ball B.center B.a)

/-- The averaging denominator is strictly positive. -/
theorem size_pos (B : Radii Ω) : 0 < size B :=
  ENNReal.toReal_pos (measure_ball_pos volume B.center B.pos).ne' measure_ball_lt_top.ne

/-- Average numerator at the i-th comparison point. -/
noncomputable def moved (B : Radii Ω) (t : ℝ) (g : Plane → ℝ) (i : ℕ) (x : Plane) :=
  ∫ z in ball B.center B.a, g (zoom z (1-amount t i) x)

variable (a : Parameters B r K N) (ht : 0 < t) (hk : K*t ≤ 1)
    (hm : StronglyMeasurable g) (hi : Integrable g) (hp : ∀ x, 0 ≤ g x)
include a ht hk hm hi hp

/-- Absolute integrability on the product of the strip and the
ball. The inverse Jacobian is bounded independently of the index. -/
theorem Parameters.product (hj : i < N) :
    Integrable (fun p : Plane × Plane => g (zoom p.2 (1-amount t i) p.1))
      ((volume.restrict (strip B t)).prod (volume.restrict (ball B.center B.a))) := by
  have hu := (a.amount_bounds ht hk hj).2.2
  have hv : 0 < 1-amount t i := by linarith
  have h : StronglyMeasurable (fun p : Plane × Plane => g (zoom p.2 (1-amount t i) p.1)) :=
    hm.comp_measurable (show Measurable (fun p : Plane × Plane =>
      zoom p.2 (1-amount t i) p.1) by unfold zoom; fun_prop)
  apply (integrable_prod_iff' h.aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall fun z => (zoom_finite z hv hi).integrableOn,?_⟩
  have hf : IntegrableOn (fun _ => (1-amount t i)⁻¹^2*∫ y, g y)
      (ball B.center B.a) volume := integrableOn_const measure_ball_lt_top.ne
  refine Integrable.mono' hf h.norm.integral_prod_left'.aestronglyMeasurable ?_
  filter_upwards with z
  simp only [Real.norm_of_nonneg (hp _)]
  rw [Real.norm_of_nonneg (integral_nonneg (fun x => hp _))]
  exact (integral_mono_measure Measure.restrict_le_self (Eventually.of_forall fun x => hp _)
    (zoom_finite z hv hi)).trans_eq (by rw [zoom_integral z hv hm,smul_eq_mul])

/-- Fubini gives an integrable function of the original boundary point. -/
theorem Parameters.moved_finite (hj : i < N) : IntegrableOn (moved B t g i) (strip B t) :=
  (a.product ht hk hm hi hp hj).integral_prod_left

/-- The band estimate averaged over all centers is uniform in the
number of comparison points. -/
theorem Parameters.averaged :
    (∫ x in strip B t, ∑ i ∈ Finset.range N, moved B t g i x) ≤
      size B*(4*∫ y in strip B (K*t), g y) := by
  rw [integral_finset_sum _ (fun i h => a.moved_finite ht hk hm hi hp (Finset.mem_range.mp h))]
  let F := fun (i : ℕ) (z : Plane) => ∫ x in strip B t, g (zoom z (1-amount t i) x)
  have he (i) (hj : i ∈ Finset.range N) :
      (∫ x in strip B t, moved B t g i x) = ∫ z in ball B.center B.a, F i z :=
    integral_integral_swap (f := fun x z => g (zoom z (1-amount t i) x))
      (a.product ht hk hm hi hp (Finset.mem_range.mp hj))
  have hf (i) (hj : i ∈ Finset.range N) : IntegrableOn (F i) (ball B.center B.a) :=
    (a.product ht hk hm hi hp (Finset.mem_range.mp hj)).integral_prod_right
  rw [Finset.sum_congr rfl he,← integral_finset_sum _ hf]
  have h := setIntegral_mono_on (integrable_finset_sum _ hf)
    (integrableOn_const (C := 4*∫ y in strip B (K*t), g y) measure_ball_lt_top.ne)
    measurableSet_ball (fun z hz => a.transport ht hk hz hm hi hp)
  exact h.trans_eq (by rw [setIntegral_const,smul_eq_mul]; rfl)

end BoundaryStrip

end CNSAV.Domain
