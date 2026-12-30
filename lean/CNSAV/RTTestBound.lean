import CNSAV.RTFluxTest

/-! An operator-norm estimate of the divergence of each fixed normal-moment test. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace Raviart
variable {x y z v w : Plane} {f g : Plane → Plane} {T : Triangle}
    {i j : Fin 3} {s t a b c M : ℝ} {φ ψ : Plane → ℝ}
    {n : ℕ} {h A κ : ℝ} {mesh : Triangulation Ω n h A}
variable {d e : Fin 3 → ℝ × ℝ} {L : Plane →L[ℝ] Plane}

/-- The absolute value of the trace of the two-dimensional derivative. -/
theorem divergence_bound (f : Plane → Plane) (x : Plane) :
    ‖divPoint f x‖ ≤ 2*‖fderiv ℝ f x‖ := by
  have hi (i : Fin 2) : ‖fderiv ℝ f x (axis i) i‖ ≤ ‖fderiv ℝ f x‖ :=
    (PiLp.norm_apply_le _ _).trans (((fderiv ℝ f x).le_opNorm _).trans_eq (by simp [axis]))
  rw [two_mul]
  exact (norm_add_le _ _).trans (add_le_add (hi _) (hi _))

/-- Differentiating the test differentiates either its fixed vector polynomial
or the scalar observation. Only one derivative of the input occurs. -/
theorem trial_derivative (hf : ContDiff ℝ ∞ f) (j : Fin 3) (s : ℝ) (x : Plane) :
    ‖fderiv ℝ (trial j s f) x‖ ≤
      ‖direction j‖*‖f x‖*‖fderiv ℝ (probe j s) x‖+
      ‖direction j‖*‖fderiv ℝ f x‖*‖probe j s x‖ := by
  have hd := (direction j).hasFDerivAt.comp x ((hf.differentiable (by simp) x).hasFDerivAt)
  change ‖fderiv ℝ (fun y => (direction j ∘ f) y • probe j s y) x‖ ≤ _
  rw [fderiv_fun_smul hd.differentiableAt ((probe_smooth j s).differentiable (by simp) x),
    hd.fderiv]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_right ((direction j).le_opNorm _) (norm_nonneg _)
  · rw [ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)

/-- One squared constant on the compact unit cell works for any smooth
input, irrespective of the eventual physical frame. -/
theorem probe_bound (j : Fin 3) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Plane → Plane, ContDiff ℝ ∞ f → ∀ x ∈ reference,
      ‖divPoint (trial j s f) x‖^2 ≤ C*(‖f x‖^2+‖fderiv ℝ f x‖^2) := by
  have h := probe_smooth j s
  have hc := h.continuous.norm.add ((h.continuous_fderiv (by simp)).norm)
  obtain ⟨D,hD⟩ := compact_reference.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨2*(2*‖direction j‖*|D|)^2,by positivity,?_⟩
  intro f hf x hx
  have he := hD x hx
  simp only [Real.norm_eq_abs] at he
  have h₀ := ((le_abs_self _).trans he).trans (le_abs_self D)
  have hp : ‖probe j s x‖ ≤ |D| := (le_add_of_nonneg_right (norm_nonneg _)).trans h₀
  have hq : ‖fderiv ℝ (probe j s) x‖ ≤ |D| :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans h₀
  have h₁ := (trial_derivative hf j s x).trans (add_le_add
    (mul_le_mul_of_nonneg_left hq (by positivity)) (mul_le_mul_of_nonneg_left hp (by positivity)))
  have h₂ : ‖divPoint (trial j s f) x‖ ≤
      (2*‖direction j‖*|D|)*(‖f x‖+‖fderiv ℝ f x‖) :=
    (divergence_bound _ _).trans ((mul_le_mul_of_nonneg_left h₁ zero_le_two).trans_eq (by ring))
  refine (pow_le_pow_left₀ (norm_nonneg _) h₂ 2).trans ?_
  rw [mul_pow]
  nlinarith only [mul_nonneg (sq_nonneg (2*‖direction j‖*|D|))
    (sq_nonneg (‖f x‖-‖fderiv ℝ f x‖))]

end Raviart

end CNSAV.Domain
