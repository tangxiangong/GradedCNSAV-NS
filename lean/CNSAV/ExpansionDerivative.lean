import CNSAV.FieldDerivative
import CNSAV.RadialAction
import CNSAV.PlaneSmooth

/-! Derivative of a dilated L² field on the bounded physical region. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ} {hs : strong Ω ≤ bounded Ω}
variable {x y z : Whole Plane} {G H : Whole Tensor} {φ : Plane → ℝ} {f : Plane → Plane}
variable {c t : Plane} {s d : ℝ} {B : Radii Ω}

/-- A smooth compactly supported field has a uniform derivative bound. -/
theorem smooth_derivative_bound (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖fderiv ℝ f z‖ ≤ C := by
  obtain ⟨C,hC⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hf.continuous_fderiv (by simp))
  exact ⟨C,(norm_nonneg _).trans (hC 0),hC⟩

/-- Classical differentiation on a straight line of arbitrary direction. -/
theorem line_derivative (hf : ContDiff ℝ ∞ f) (c v : Plane) (s : ℝ) :
    HasDerivAt (fun r : ℝ => f (c+r • v)) (fderiv ℝ f (c+s • v) v) s := by
  have h : HasDerivAt (fun r : ℝ => c+r • v) v s := by
    simpa using ((hasDerivAt_id' s).smul_const v).const_add c
  exact (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s h

/-- A uniform bound on the error of a scalar slope, independent of
the distance between the two distinct parameter values. -/
theorem line_slope (hf : ContDiff ℝ ∞ f) (hb : ∀ z, ‖fderiv ℝ f z‖ ≤ C)
    (c v : Plane) (hd : d ≠ s) :
    ‖slope (fun r : ℝ => f (c+r • v)) s d-fderiv ℝ f (c+s • v) v‖ ≤ 2*C*‖v‖ := by
  have ht := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hf.differentiable (by simp) x) (fun x _ => hb x)
    (convex_univ : Convex ℝ (Set.univ : Set Plane)) (mem_univ (c+s • v)) (mem_univ (c+d • v))
  have h₁ := ((fderiv ℝ f (c+s • v)).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _))
  rw [add_sub_add_left_eq_sub,← sub_smul,norm_smul] at ht
  apply (norm_sub_le _ _).trans
  rw [slope_def_module,norm_smul,norm_inv]
  have h₂ := mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr (norm_nonneg (d-s)))
  rw [mul_left_comm ‖d-s‖⁻¹ C,inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hd))] at h₂
  linarith only [h₁,h₂]

/-- Differentiability of the expansion parameter in physical mass.
The derivative is the radius vector contracted with the unscaled
Jacobian at the expanded argument. -/
theorem pull_derivative (B : Radii Ω) (hx : x ∈ planeSmooth) (hp : 0 < s) :
    HasDerivAt (fun t => pull B t x) (radial B (tensorAt B s x)) s := by
  obtain ⟨f,hf,hc,he⟩ := hx
  let a := fun (r : ℝ) (t : Plane) => f (zoom B.center r t)
  let y := fun t => fderiv ℝ f (zoom B.center s t) (t-B.center)
  have ha : ∀ᶠ r in 𝓝 s, pull B r x =ᵐ[area Ω] a r := by
    filter_upwards [lt_mem_nhds hp] with r hr
    exact (localize_ae Ω _).trans (ae_restrict_of_ae ((scaleAt_ae B.center hr x).trans
      ((zoom_quasi B.center hr).ae_eq he)))
  have hy : radial B (tensorAt B s x) =ᵐ[area Ω] y := by
    have ht : tensorAt B s x =ᵐ[area Ω] jacobian f ∘ zoom B.center s :=
      (localize_ae Ω _).trans (ae_restrict_of_ae ((scaleAt_ae B.center hp _).trans
        ((zoom_quasi B.center hp).ae_eq (smooth_first hf hc he).2)))
    filter_upwards [radial_ae B (tensorAt B s x),ht] with t h₁ h₂
    rw [h₁,h₂]
    exact jacobian_action _ _ _
  obtain ⟨M,hm,hb⟩ := smooth_derivative_bound hf hc
  refine field_derivative (b := fun _ => 2*M*B.b) ha hy
    (Eventually.of_forall (fun _ => line_derivative hf _ _ _)) (integrable_const _) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  filter_upwards [ae_restrict_mem (μ := volume) Ω.isOpen.measurableSet] with t ht
  have h := Metric.mem_ball.mp (B.outside ht)
  rw [dist_eq_norm] at h
  exact (line_slope hf hb B.center (t-B.center) (show r ≠ s from hr)).trans
    (mul_le_mul_of_nonneg_left h.le (by positivity))

end CNSAV.Domain
