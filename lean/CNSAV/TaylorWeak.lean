import CNSAV.TaylorMean
import CNSAV.ZoomSecond
import CNSAV.EventuallyBoundedIntegral

/-! Extend the vertex estimate to distributional second derivatives by inward smoothing and Fatou's lemma. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Whole E} {G : Whole (Plane →L[ℝ] E)}
    {f : Plane → E} {g : Plane → Plane →L[ℝ] E}
    {B : Radii Ω} {x y z : Plane} {r s R M : ℝ}
variable {H : Whole (Plane →L[ℝ] Plane →L[ℝ] E)} {h : ℝ} {T : Triangle}
namespace Taylor
variable [CompleteSpace E]

/-- The closed-point remainder for a continuous representative
with two weak derivatives. Neither derivative needs an exterior trace. -/
theorem weak (hc : ContinuousOn f (closure Ω.region))
    (he : X =ᵐ[area Ω] f) (hg : G =ᵐ[area Ω] g)
    (hd : WeakDerivative Ω.region X G) (hh : WeakDerivative Ω.region G H)
    (hy : y ∈ closure Ω.region) :
    Integrable (fun x => ‖remainder f g y x‖^2) (area Ω) ∧
    (∫ x, ‖remainder f g y x‖^2 ∂area Ω) ≤ (diam Ω.region)^4*‖H‖^2 := by
  obtain ⟨B⟩ := Ω.radii
  obtain ⟨σ,hs,hσ⟩ := InteriorZoom.gradient_subsequence B hd
  let p n := InteriorZoom.smooth B.center B.a (σ n) X
  let F n x := ‖remainder (p n) (fderiv ℝ (p n)) y x‖^2
  have hp (n) : ContDiff ℝ ∞ (p n) := InteriorZoom.regular _ B.pos _ _
  have hi (n) : Integrable (F n) (area Ω) := (smooth (hp n) hy).1
  have hb (n) : (∫ x, F n x ∂area Ω) ≤ (diam Ω.region)^4*‖H‖^2 :=
    (smooth (hp n) hy).2.trans (mul_le_mul_of_nonneg_left
      (InteriorZoom.hessian_mass B hd hh (σ n)) (by positivity))
  have hlim (z) (hz : z ∈ closure Ω.region) :
      Tendsto (fun n => p n z) atTop (𝓝 (f z)) :=
    (InteriorZoom.closed_limit B hc he hz).comp hs.tendsto_atTop
  have ht : ∀ᵐ x ∂area Ω, Tendsto (fun n => F n x) atTop (𝓝 (‖remainder f g y x‖^2)) := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet,hσ,hg] with x hx ht he'
    rw [he'] at ht
    let L := ContinuousLinearMap.apply ℝ E (y-x)
    have h := (L.continuous.tendsto _).comp ht
    exact (((hlim _ hy).sub (hlim _ (subset_closure hx))).sub h).norm.pow 2
  refine eventual_integral_bound (F := F) (by positivity)
    (aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hi n).aestronglyMeasurable) ht)
    (fun _ => sq_nonneg _) hi (fun _ _ => sq_nonneg _) hb ?_
  exact ht.mono fun _ h => (ENNReal.tendsto_ofReal h).liminf_eq.ge

end Taylor

end CNSAV.Domain
