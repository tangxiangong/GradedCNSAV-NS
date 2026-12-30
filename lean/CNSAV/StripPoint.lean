import CNSAV.StripKernel

/-! The pointwise comparison integrated over every center in the inner ball. -/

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

private theorem ball_pull (x : Plane) (hp : 0 < s)
    (hi : Integrable g (area Ω)) (hm : StronglyMeasurable g) (h₀ : ∀ y, 0 ≤ g y)
    (hh : ∀ z ∈ ball B.center B.a, zoom z (1-s) x ∈ Ω.region) :
    IntegrableOn (fun z => g (zoom z (1-s) x)) (ball B.center B.a) ∧
      (∫ z in ball B.center B.a, g (zoom z (1-s) x)) ≤ s⁻¹^2*∫ y, g y ∂area Ω := by
  let U := Ω.region.indicator g
  unfold area at hi
  have hu : Integrable U := IntegrableOn.integrable_indicator (μ := volume)
    (f := g) (s := Ω.region) hi Ω.isOpen.measurableSet
  have hv := zoom_finite x hp hu
  have he : (fun z => g (zoom z (1-s) x)) =ᵐ[volume.restrict (ball B.center B.a)]
      fun z => U (zoom x s z) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    rw [← exchange s x z]
    exact (indicator_of_mem (hh z hz) g).symm
  refine ⟨hv.integrableOn.congr_fun_ae he.symm,?_⟩
  have hh' (z) : 0 ≤ U (zoom x s z) := indicator_nonneg (fun y _ => h₀ y) _
  rw [integral_congr_ae he]
  refine (integral_mono_measure Measure.restrict_le_self (Eventually.of_forall hh') hv).trans_eq ?_
  unfold U
  rw [zoom_integral x hp (hm.indicator Ω.isOpen.measurableSet),smul_eq_mul,
    integral_indicator Ω.isOpen.measurableSet]
  rfl

/-- Integration over the ball moves the point only in the specified
annulus. The change of variables costs the square of the inverse fraction. -/
theorem Parameters.slice_cost (a : Parameters B r K N) (ht : 0 < t) (hk : K*t ≤ 1)
    (hi : i < N) (hx : x ∈ strip B t) (hf : Measurable f)
    (hj : Integrable (fun y => layer B K (K*t) r f (x,y)) (area Ω)) :
    IntegrableOn (fun z => layer B K (K*t) r f (x,zoom z (1-amount t i) x))
        (ball B.center B.a) ∧
      (∫ z in ball B.center B.a, layer B K (K*t) r f (x,zoom z (1-amount t i) x)) ≤
        (amount t i)⁻¹^2*slice B K (K*t) r f x := by
  have hp : 0 < amount t i := by linarith [(a.amount_bounds ht hk hi).1]
  have h : Measurable (layer B K (K*t) r f) :=
    (differences_measurable hf r).indicator (annulus_measurable B K (K*t))
  have hm : StronglyMeasurable (fun y => layer B K (K*t) r f (x,y)) :=
    (h.comp (show Measurable (fun y : Plane => (x,y)) from
      measurable_const.prodMk measurable_id)).stronglyMeasurable
  exact ball_pull (B := B) (g := fun y => layer B K (K*t) r f (x,y)) x hp hj hm
    (fun y => layer_nonneg B K (K*t) r f (x,y))
    (fun z hz => (a.move ht hk hi hz hx).1.1)

/-- At almost every point of the strip a single comparison costs
one moved mass and the matching annular slice. -/
theorem Parameters.point (a : Parameters B r K N) (hr : 0 < r)
    (ht : 0 < t) (hk : K*t ≤ 1) (hi : i < N) (hx : x ∈ strip B t)
    (hf : Measurable f) (hm : Integrable (fun x => ‖f x‖^2))
    (hj : Integrable (fun y => layer B K (K*t) r f (x,y)) (area Ω)) :
    size B*‖f x‖^2 ≤ 2*moved B t (fun z => ‖f z‖^2) i x +
      cost B K r*t^(2*r)*slice B K (K*t) r f x := by
  obtain ⟨hv,he⟩ := a.slice_cost ht hk hi hx hf hj
  have hp : 0 < amount t i := by linarith [(a.amount_bounds ht hk hi).1]
  have hu : IntegrableOn (fun z => ‖f (zoom z (1-amount t i) x)‖^2) (ball B.center B.a) := by
    simp_rw [exchange (amount t i)]
    exact (zoom_finite x hp hm).integrableOn
  let D := 2*(B.a*(K*t))^(2+2*r)
  have h₀ := zero_lt_one.trans a.one
  have ha := B.pos
  have hd : 0 ≤ D := by unfold D; positivity
  have h := setIntegral_mono_on (integrableOn_const (C := ‖f x‖^2) measure_ball_lt_top.ne)
    ((hu.const_mul 2).add (hv.const_mul D)) measurableSet_ball
    (fun z hz => annulus_bound hr h₀ ht (a.move ht hk hi hz hx).2 f)
  simp only [Pi.add_apply] at h
  rw [setIntegral_const,smul_eq_mul,integral_add (hu.const_mul _) (hv.const_mul _),
    integral_const_mul,integral_const_mul] at h
  refine h.trans (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_left he hd).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (a.scaling ht hk hi)
    (integral_nonneg fun _ => layer_nonneg _ _ _ _ _ _)

end BoundaryStrip

end CNSAV.Domain
