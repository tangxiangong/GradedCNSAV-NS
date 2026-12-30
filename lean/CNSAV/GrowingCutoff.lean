import CNSAV.ProbabilityKernel
import CNSAV.PolynomialGradient

/-! Cutting off smooth H¹ fields at increasing radii. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ} {hs : strong Ω ≤ bounded Ω}
variable {x y z : Whole Plane} {G H : Whole Tensor} {φ : Plane → ℝ} {f : Plane → Plane}
variable {c t : Plane} {s d : ℝ} {B : Radii Ω}

/-- Unit bump evaluated at scale s. Its support radius tends to
infinity as s decreases to zero. -/
noncomputable def taper (s : ℝ) : Plane → ℝ := unitBump ∘ zoom 0 s

/-- The scaled cutoff is smooth and compactly supported. -/
theorem taper_kernel (hp : 0 < s) : Kernel (taper s) :=
  ⟨unitBump.contDiff.comp (zoom_smooth 0 s),
    unitBump.hasCompactSupport.comp_homeomorph (zoomHomeo 0 hp)⟩

/-- Uniform absolute bound. -/
theorem taper_bound (s : ℝ) (t : Plane) : ‖taper s t‖ ≤ 1 := by
  rw [taper,Function.comp_apply,Real.norm_of_nonneg unitBump.nonneg]
  exact unitBump.le_one

/-- At each fixed point the cutoff is eventually one in a neighborhood,
so no derivative error remains there either. -/
theorem taper_local (t : Plane) : ∀ᶠ s in 𝓝[>] (0:ℝ), taper s =ᶠ[𝓝 t] 1 := by
  have he : Tendsto (fun s => zoom 0 s t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h : Tendsto (fun s : ℝ => s • t) (𝓝[>] 0) (𝓝 ((0:ℝ) • t)) :=
      (continuous_id.smul (continuous_const (y := t))).continuousAt.continuousWithinAt
    simpa [zoom] using h
  filter_upwards [he.eventually (Metric.ball_mem_nhds _ unitBump.rIn_pos)] with s hs
  exact (unitBump.eventuallyEq_one_of_mem_ball hs).comp_tendsto
    ((zoom_smooth 0 s).continuous.tendsto t)

/-- Uniform bound for the full derivative of the slowly varying cutoffs. -/
theorem taper_derivative : ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Ioo (0:ℝ) 1, ∀ t,
    ‖fderiv ℝ (taper s) t‖ ≤ C := by
  have hu : ContDiff ℝ ∞ unitBump := unitBump.contDiff
  obtain ⟨C,h⟩ := (unitBump.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hu.continuous_fderiv (by simp))
  refine ⟨C,(norm_nonneg _).trans (h 0),?_⟩
  intro s hs t
  have h₁ : Differentiable ℝ unitBump := hu.differentiable (by simp)
  rw [taper,((h₁ _).hasFDerivAt.comp _ (zoom_fderiv _ _ _)).fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg hs.1.le,ContinuousLinearMap.norm_id,mul_one]
  exact (mul_le_of_le_one_right (norm_nonneg _) hs.2.le).trans (h _)

/-- The truncated Jacobian has an integrable squared majorant in
terms of the original field and its gradient. -/
theorem taper_gradient (hf : ContDiff ℝ ∞ f) (hp : 0 < s)
    (hc : ∀ t, ‖fderiv ℝ (taper s) t‖ ≤ C) (t : Plane) :
    ‖jacobian (taper s • f) t‖ ≤ 2*(‖jacobian f t‖+C*‖f t‖) := by
  have h : ‖jacobian (taper s • f) t‖ ≤ 2*‖fderiv ℝ (taper s • f) t‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    linarith only [jacobian_bound (taper s • f) t]
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [fderiv_smul ((taper_kernel hp).smooth.differentiable (by simp) t)
    (hf.differentiable (by simp) t)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (taper_bound _ _)).trans (jacobian_op _ _)
  · rw [ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_mul_of_nonneg_right (hc _) (norm_nonneg _)

end CNSAV.Domain
