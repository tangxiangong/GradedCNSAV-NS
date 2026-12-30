import CNSAV.KernelGradient
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! Normalized mollifiers at positive radii with an explicit L¹ derivative cost. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ} {hs : strong Ω ≤ bounded Ω}
variable {x y z : Whole Plane} {G H : Whole Tensor} {φ : Plane → ℝ} {f : Plane → Plane}
variable {c t : Plane} {s d : ℝ} {B : Radii Ω}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {k l : Plane → ℝ} {X Y : Whole E}

/-- A smooth probability kernel supported in the indicated closed ball. -/
structure Mollifier (s : ℝ) (k : Plane → ℝ) : Prop extends Kernel k where
  /-- Pointwise positivity in the weak sense. -/
  positive : ∀ p, 0 ≤ k p
  /-- Unit signed mass. -/
  unit : (∫ p, k p)=1
  /-- Support radius measured in the original Euclidean length. -/
  radius : ∀ p, k p ≠ 0 → ‖p‖ ≤ s

/-- Fixed smooth cutoff on the unit disk. -/
noncomputable def unitBump : ContDiffBump (0 : Plane) :=
  ⟨1/2,1,by norm_num,by norm_num⟩

/-- The normalizing denominator is the integral over the full plane. -/
noncomputable def density := unitBump.normed volume

/-- All mass, sign and support requirements hold for the actual bump. -/
theorem unit_density : Mollifier 1 density := by
  refine ⟨⟨unitBump.contDiff_normed,?_⟩,unitBump.nonneg_normed,unitBump.integral_normed,?_⟩
  · change IsCompact (tsupport (unitBump.normed volume))
    rw [unitBump.tsupport_normed_eq]
    exact isCompact_closedBall _ _
  · intro p hp
    have h : p ∈ Function.support (unitBump.normed volume) := hp
    rw [unitBump.support_normed_eq,Metric.mem_ball,dist_zero_right] at h
    exact h.le

/-- A mass-one kernel has L¹ norm exactly one. -/
theorem Mollifier.weight_one (a : Mollifier s k) : weight k=1 := by
  unfold weight
  simp_rw [Real.norm_of_nonneg (a.positive _)]
  exact a.unit

/-- Standard two-dimensional rescaling of the fixed probability density. -/
noncomputable def scaledDensity (s : ℝ) := (s⁻¹^2) • (density ∘ zoom 0 s⁻¹)

/-- Scaling preserves the probability normalization and multiplies
the support radius by exactly the scale parameter. -/
theorem scaled_density (hp : 0 < s) : Mollifier s (scaledDensity s) := by
  have a := unit_density
  have hi := inv_pos.mpr hp
  have h (p) : scaledDensity s p=s⁻¹^2*density (zoom 0 s⁻¹ p) := rfl
  refine ⟨⟨contDiff_const.smul (a.smooth.comp (zoom_smooth _ _)),?_⟩,
    fun p => mul_nonneg (sq_nonneg _) (a.positive _),?_,?_⟩
  · exact HasCompactSupport.smul_left (f := fun _ => s⁻¹^2)
      (a.compact.comp_homeomorph (zoomHomeo 0 hi))
  · simp_rw [h]
    rw [integral_const_mul,zoom_integral _ hi a.smooth.continuous.stronglyMeasurable,
      smul_eq_mul,inv_inv,a.unit]
    field_simp
  · intro p he
    have hz := a.radius (zoom 0 s⁻¹ p) (by
      intro hz
      exact he (by rw [h,hz,mul_zero]))
    rw [zoom,sub_zero,zero_add,norm_smul,Real.norm_of_nonneg hi.le,
      inv_mul_le_iff₀ hp,mul_one] at hz
    exact hz

/-- One derivative of the rescaled kernel pays one extra inverse length. -/
theorem scaled_derivative (s : ℝ) (v p : Plane) :
    fderiv ℝ (scaledDensity s) p v=
      s⁻¹^3*fderiv ℝ density (zoom 0 s⁻¹ p) v := by
  have h := ((unit_density.smooth.differentiable (by simp) _).hasFDerivAt.comp p
    (zoom_fderiv 0 s⁻¹ p)).const_smul (s⁻¹^2)
  rw [scaledDensity,h.fderiv,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,map_smul,smul_eq_mul,smul_eq_mul]
  ring

/-- The L¹ cost of a directional derivative scales as s⁻¹ in dimension two. -/
theorem scaled_weight (hp : 0 < s) (v : Plane) :
    weight (fun p => fderiv ℝ (scaledDensity s) p v)=
      s⁻¹*weight (fun p => fderiv ℝ density p v) := by
  have h := (unit_density.along v).smooth.continuous.norm.stronglyMeasurable
  unfold weight
  simp_rw [scaled_derivative s,Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < s⁻¹^3)]
  have he := zoom_integral 0 (inv_pos.mpr hp) h
  simp only [Real.norm_eq_abs,smul_eq_mul,inv_inv] at he
  rw [integral_const_mul,he]
  ring_nf
  field_simp

/-- One uniform cost controls both gradient entries at all radii. -/
theorem scaled_derivativeWeight (hp : 0 < s) :
    derivativeWeight (scaledDensity s)=s⁻¹*derivativeWeight density := by
  rw [derivativeWeight,scaled_weight hp,scaled_weight hp,← mul_add,derivativeWeight]

end CNSAV.Domain
