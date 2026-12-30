import CNSAV.InteriorDerivative
import CNSAV.SegmentIntegral
import CNSAV.BoundarySmoothing
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Convergence of the field and the derivative and a uniform Hessian bound for inward convolution. -/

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
namespace InteriorZoom

private theorem decrease {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) (x : F) : ‖a • x‖^2 ≤ ‖x‖^2 := by
  rw [norm_smul,Real.norm_of_nonneg ha]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) hb) 2

/-- A second weak derivative is sampled with a second contraction
factor. The norm bound is independent of the auxiliary inner radius. -/
theorem hessian_mass (B : Radii Ω)
    (hd : WeakDerivative Ω.region X G) (hh : WeakDerivative Ω.region G H) (n : ℕ) :
    (∫ x, ‖fderiv ℝ (fderiv ℝ (smooth B.center B.a n X)) x‖^2 ∂area Ω) ≤ ‖H‖^2 := by
  obtain ⟨hi,he⟩ := gradient_mass B hh n
  have hm : factor n ≤ 1 := sub_le_self _ (radiusSeq_pos _).le
  have hd' := (regular B.center B.pos n X).fderiv_right (m := ∞) (by simp)
  refine (integral_mono_ae (area_integrable Ω
    (((continuous_norm (E := Plane →L[ℝ] Plane →L[ℝ] E)).comp
      (hd'.continuous_fderiv (by simp))).pow 2)) hi ?_).trans he
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  have he' : fderiv ℝ (smooth B.center B.a n X) =ᶠ[𝓝 x]
      factor n • smooth B.center B.a n G := by
    filter_upwards [Ω.isOpen.mem_nhds hx] with y hy using local_gradient B hd n hy
  simp only [Function.comp_apply]
  rw [he'.fderiv_eq,fderiv_const_smul
    ((regular B.center B.pos n G).differentiable (by simp) x)]
  exact decrease (F := Plane →L[ℝ] Plane →L[ℝ] E) (positive n).le hm _

variable [CompleteSpace E]

/-- Strong convergence of the sampled first derivative gives an
almost everywhere convergent subsequence without boundary assumptions. -/
theorem gradient_subsequence (B : Radii Ω) (hd : WeakDerivative Ω.region X G) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ x ∂area Ω,
      Tendsto (fun n => fderiv ℝ (smooth B.center B.a (σ n) X) x) atTop (𝓝 (G x)) := by
  obtain ⟨σ,hs,ht⟩ := (tendstoInMeasure_of_tendsto_Lp
    (samples_limit B.center B.pos G)).exists_seq_tendsto_ae
  refine ⟨σ,hs,?_⟩
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet,ae_restrict_of_ae ht,
    ae_restrict_of_ae (ae_all_iff.mpr (fun n => samples_ae B.center B.pos n G))] with x hx h h'
  have he := (factor_limit.comp hs.tendsto_atTop).smul h
  rw [one_smul] at he
  refine he.congr' (Eventually.of_forall fun n => ?_)
  change factor (σ n) • samples B.center B.a (σ n) G x=_
  rw [h' _]
  exact (local_gradient B hd _ hx).symm

/-- For a continuous representative, the same inward averages
converge even at a corner, without using exterior values. -/
theorem closed_limit (B : Radii Ω) (hc : ContinuousOn f (closure Ω.region))
    (he : X =ᵐ[area Ω] f) (hy : y ∈ closure Ω.region) :
    Tendsto (fun n => smooth B.center B.a n X y) atTop (𝓝 (f y)) := by
  have e := Ω.convex.interior_closure_eq_interior_of_nonempty_interior
    (show (interior Ω.region).Nonempty by rw [Ω.isOpen.interior_eq]; exact Ω.nonempty)
  rw [Ω.isOpen.interior_eq] at e
  have hi : ball B.center (2*B.a) ⊆ interior (closure Ω.region) := by rw [e]; exact B.inside
  have he' : X =ᵐ[volume.restrict (interior (closure Ω.region))] f := by rw [e]; exact he
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [uniform Ω.convex.closure (compact_closure Ω) B.pos hi hc he'
    (half_pos hε)] with n hn
  rw [dist_eq_norm]
  exact (hn y hy).trans_lt (half_lt_self hε)

end InteriorZoom

end CNSAV.Domain
