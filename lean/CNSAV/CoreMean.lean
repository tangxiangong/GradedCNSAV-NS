import CNSAV.DepthDerivative
import CNSAV.HalfOscillation
import CNSAV.MassVariance

/-! Mean subtraction for a smooth scalar and the unweighted estimate on the inner homothetic copy of the polygon. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {x y z c : Plane} {φ : Plane → ℝ} {f : Plane → Plane}
    {s t a C : ℝ} {p q : Scalar Ω} {u v : Velocity Ω} {B : Radii Ω}
variable {w z₀ : Scalar Ω} {i j : Fin 2} {ψ : Plane → ℝ}
    {R M D L K t₀ b d r : ℝ} {X Y : Whole ℝ} {S : Set Plane}
namespace Conjugacy

/-- Every globally continuous scalar defines a mass class on the bounded polygon. -/
theorem scalar_mem (Ω : Polygon) (hf : Continuous φ) : MemLp φ 2 (area Ω) :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
    (area_integrable Ω (hf.norm.pow 2))

/-- The double integral equals twice the area times the scalar variance. -/
theorem double_formula (Ω : Polygon) (hf : Continuous φ) :
    (∫ y, ∫ x, (φ x-φ y)^2 ∂area Ω ∂area Ω)=
      2*(area Ω).real univ*(∫ x, φ x^2 ∂area Ω)-2*(∫ x, φ x ∂area Ω)^2 := by
  have he := (scalar_mem Ω hf).coeFn_toLp
  have h := mass_variance he
  rw [mass_square_ae he,integral_one,integral_congr_ae he] at h
  simpa only [Real.norm_eq_abs,sq_abs] using h

/-- The same oscillation is bounded by the mass about any constant. -/
theorem centered_upper (Ω : Polygon) (hf : Continuous φ) (m : ℝ) :
    (∫ y, ∫ x, (φ x-φ y)^2 ∂area Ω ∂area Ω) ≤
      2*(area Ω).real univ*(∫ x, (φ x-m)^2 ∂area Ω) := by
  have h := double_formula Ω (φ := fun x => φ x-m) (hf.sub continuous_const)
  simp only [sub_sub_sub_cancel_right] at h
  exact h.trans_le (sub_le_self _ (mul_nonneg zero_le_two (sq_nonneg _)))

/-- Eliminate the mean by averaging over the fixed original polygon. -/
theorem remove_mean (Ω : Polygon) (hf : ContDiff ℝ ∞ φ) :
    ∃ m : ℝ, (∫ x, (φ x-m)^2 ∂area Ω) ≤
      4*(diam Ω.region)^2*∫ x, ‖nabla φ x‖^2 ∂area Ω := by
  let m := (∫ x, φ x ∂area Ω)/(area Ω).real univ
  have ha := area_positive Ω
  have hz : (∫ x, φ x-m ∂area Ω)=0 := by
    rw [integral_sub (area_integrable Ω hf.continuous) (integrable_const _),
      integral_const,smul_eq_mul,mul_comm,show m=(∫ x, φ x ∂area Ω)/(area Ω).real univ from rfl,
      div_mul_cancel₀ _ ha.ne',sub_self]
  have h := double_formula Ω (φ := fun x => φ x-m) (hf.continuous.sub continuous_const)
  simp only [sub_sub_sub_cancel_right,hz,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,mul_zero,sub_zero] at h
  refine ⟨m,le_of_mul_le_mul_left ?_ (mul_pos zero_lt_two ha)⟩
  rw [← h]
  exact (double_cost Ω hf).trans_eq (by ring)

/-- Under the half contraction the new gradient has the exact factor one half. -/
theorem half_gradient (hf : ContDiff ℝ ∞ φ) (c x : Plane) :
    nabla (φ ∘ zoom c (1/2)) x=(1/2:ℝ) • nabla φ (zoom c (1/2) x) := by
  ext i
  rw [nabla_apply,((hf.differentiable (by simp) _).hasFDerivAt.comp _ (zoom_fderiv _ _ _)).fderiv,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,
    map_smul,PiLp.smul_apply,nabla_apply]

/-- Poincaré estimate at the inner scale, where the depth is bounded
below before changing variables back to the original domain. -/
theorem core_mean (B : Radii Ω) (hf : ContDiff ℝ ∞ φ) :
    ∃ m : ℝ, B.a^2*(∫ x, (φ (zoom B.center (1/2) x)-m)^2 ∂area Ω) ≤
      16*(diam Ω.region)^2*∫ x, energy B φ x ∂area Ω := by
  let f := φ ∘ zoom B.center (1/2)
  have hs : ContDiff ℝ ∞ f := hf.comp (zoom_smooth _ _)
  obtain ⟨m,hm⟩ := remove_mean Ω hs
  have h₀ : ∀ᵐ x ∂area Ω, B.a^2*‖nabla f x‖^2 ≤ energy B φ (zoom B.center (1/2) x) := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    have hd : B.a*(1/2) ≤ depth B (zoom B.center (1/2) x) := by
      linarith only [radial B hx (show (1/2:ℝ) ∈ Ioc (0:ℝ) 1 by norm_num),depth_nonneg B x]
    unfold f
    rw [half_gradient hf,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),mul_pow,
      ← mul_assoc,← mul_pow,energy]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (mul_nonneg B.pos.le (by norm_num)) hd _) (sq_nonneg _)
  have hi := area_integrable Ω ((nabla_smooth hs).continuous.norm.pow 2)
  have hj := area_integrable Ω ((energy_cont B hf).comp (zoom_smooth B.center (1/2)).continuous)
  have he := integral_mono_ae (hi.const_mul _) hj h₀
  rw [integral_const_mul] at he
  have hk := he.trans (zoom_jacobian (subset_closure (center_mem B))
    (show (1/2:ℝ) ∈ Ioc (0:ℝ) 1 by norm_num) (energy_cont B hf) (energy_nonneg B φ))
  refine ⟨m,(mul_le_mul_of_nonneg_left hm (sq_nonneg B.a)).trans ?_⟩
  linarith only [mul_le_mul_of_nonneg_left hk (sq_nonneg (diam Ω.region))]

end Conjugacy

end CNSAV.Domain
