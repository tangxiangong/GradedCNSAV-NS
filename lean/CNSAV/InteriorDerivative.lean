import CNSAV.ScalarZoom
import CNSAV.CellPullback

/-! Interior smooth approximation for fields with arbitrary finite-dimensional target and no boundary condition. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Whole E} {G : Whole (Plane →L[ℝ] E)}
    {f : Plane → E} {g : Plane → Plane →L[ℝ] E}
    {B : Radii Ω} {x y z : Plane} {r s R M : ℝ}
namespace InteriorZoom

/-- Differentiation of the contracted average uses only the weak
derivative on the polygon. Its classical Jacobian includes the
factor from the homothety. -/
theorem local_gradient (B : Radii Ω) (hd : WeakDerivative Ω.region X G) (n : ℕ)
    (hx : x ∈ Ω.region) :
    fderiv ℝ (smooth B.center B.a n X) x=factor n • smooth B.center B.a n G x := by
  have hi : ball B.center (2*B.a) ⊆ interior Ω.region := by
    rw [Ω.isOpen.interior_eq]
    exact B.inside
  have ht := margin Ω.convex B.pos hi n hx
  rw [Ω.isOpen.interior_eq] at ht
  have m := scaled_density (radius_pos B.pos n)
  have h := ((m.smoothing X).differentiable (by simp) _).hasFDerivAt.comp x
    (zoom_fderiv B.center (factor n) x)
  let p := zoom B.center (factor n) x
  have he (v : Plane) :
      convolve (fun y => fderiv ℝ (scaledDensity (radius B.a n)) y v) X p =
        convolve (scaledDensity (radius B.a n)) G p v := by
    have hv := weak_iff.mp hd _ (m.test_on ht) v
    simp only [m.toKernel.reflection_derivative,neg_smul,integral_neg,neg_neg] at hv
    rw [convolve_swap,convolve_swap,ContinuousLinearMap.integral_apply
      (m.toKernel.integrable_swap G p)]
    simp only [ContinuousLinearMap.smul_apply]
    exact hv.symm
  ext v
  rw [smooth,smooth,Function.comp_apply,h.fderiv,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,map_smul,
    ContinuousLinearMap.smul_apply,m.toKernel.derivative]
  exact congrArg (factor n • ·) (he v)

/-- The contraction factor in the gradient cancels the inverse
area scaling in the mass norm. No boundary term is introduced. -/
theorem gradient_mass (B : Radii Ω) (hd : WeakDerivative Ω.region X G) (n : ℕ) :
    Integrable (fun x => ‖fderiv ℝ (smooth B.center B.a n X) x‖^2) (area Ω) ∧
    (∫ x, ‖fderiv ℝ (smooth B.center B.a n X) x‖^2 ∂area Ω) ≤ ‖G‖^2 := by
  let Y := factor n • samples B.center B.a n G
  have he : (fun x => ‖Y x‖^2) =ᵐ[area Ω]
      (fun x => ‖fderiv ℝ (smooth B.center B.a n X) x‖^2) := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet,
      ae_restrict_of_ae (Lp.coeFn_smul (factor n) (samples B.center B.a n G)),
      ae_restrict_of_ae (samples_ae B.center B.pos n G)] with x hx h₁ h₂
    rw [local_gradient B hd n hx]
    unfold Y
    rw [h₁,Pi.smul_apply,h₂]
  have hy : ‖Y‖ ≤ ‖G‖ := by
    unfold Y
    rw [norm_smul,Real.norm_of_nonneg (positive n).le,samples,scaleAt_norm _ (positive n),
      mul_inv_cancel_left₀ (positive n).ne',regularize_eq (radius_pos B.pos n)]
    exact (scaled_density (radius_pos B.pos n)).contraction _
  have hm := mass_integrable (Lp.memLp Y)
  refine ⟨hm.integrableOn.congr_fun_ae he,?_⟩
  rw [← integral_congr_ae he]
  refine (integral_mono_measure Measure.restrict_le_self
    (Eventually.of_forall fun _ => sq_nonneg _) hm).trans ?_
  rw [← l2_square (Lp.memLp Y),Lp.toLp_coeFn]
  exact pow_le_pow_left₀ (norm_nonneg _) hy 2

end InteriorZoom

end CNSAV.Domain
