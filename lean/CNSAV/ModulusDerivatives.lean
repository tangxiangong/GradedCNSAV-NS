import CNSAV.ModulusKernel
import CNSAV.KernelJump

/-! Uniform disk bounds for a mollifier and each signed derivative at arbitrary scale. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace Upper
variable {r s d M C : ℝ} {p t : Plane} {k : Plane → ℝ} {x y : Whole Plane}

/-- The mass error uses the reciprocal disk area. -/
theorem mass_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, ∀ hs : 0 < s, ∀ x : Whole Plane,
      ‖x-(scaled_density hs).mass x‖^2 ≤ C*(s⁻¹^2*disk x s) := by
  obtain ⟨M,hM,h⟩ := density_bound
  refine ⟨M,hM,?_⟩
  intro s hs x
  have hb (p : Plane) : ‖scaledDensity s p‖ ≤ s⁻¹^2*M := by
    rw [scaledDensity,Pi.smul_apply,norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (h _) (sq_nonneg _)
  have he := signed_error (scaled_density hs).toKernel x hb (scaled_density hs).radius
  rw [(scaled_density hs).unit,one_smul,(scaled_density hs).weight_one,one_mul] at he
  exact he.trans_eq (by ring)

/-- The derivative kernel vanishes outside the original closed disk. -/
theorem derivative_support (a : Mollifier s k) (t : Plane) (p : Plane)
    (h : fderiv ℝ k p t ≠ 0) : ‖p‖ ≤ s := by
  have hn : fderiv ℝ k p ≠ 0 := fun he => h (by rw [he,ContinuousLinearMap.zero_apply])
  have hb : tsupport k ⊆ closedBall (0:Plane) s := by
    apply closure_minimal _ isClosed_closedBall
    intro z hz
    simpa [mem_closedBall] using a.radius z hz
  simpa [mem_closedBall] using hb (support_fderiv_subset ℝ hn)

/-- A derivative costs a single inverse length. Its cancellation
allows the same disk integral to be used at every scale. -/
theorem directional_bound (t : Plane) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, ∀ hs : 0 < s, ∀ x : Whole Plane,
      s^2*‖((scaled_density hs).along t).mass x‖^2 ≤ C*(s⁻¹^2*disk x s) := by
  let k := fun p => fderiv ℝ density p t
  have a := unit_density.along t
  obtain ⟨M,h⟩ := a.compact.exists_bound_of_continuous a.smooth.continuous
  have hM := (norm_nonneg _).trans (h 0)
  have hw : 0 ≤ weight k := integral_nonneg fun _ => norm_nonneg _
  refine ⟨weight k*M,mul_nonneg hw hM,?_⟩
  intro s hs x
  have hb (p : Plane) : ‖fderiv ℝ (scaledDensity s) p t‖ ≤ s⁻¹^3*M := by
    rw [scaled_derivative,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ s⁻¹^3)]
    exact mul_le_mul_of_nonneg_left (h _) (by positivity)
  have he := signed_error ((scaled_density hs).along t) x hb
    (derivative_support (scaled_density hs) t)
  rw [zero_integral (scaled_density hs).toKernel t,zero_smul,zero_sub,norm_neg,scaled_weight hs] at he
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg s)).trans_eq ?_
  unfold k
  field_simp

end Upper

end CNSAV.Domain
