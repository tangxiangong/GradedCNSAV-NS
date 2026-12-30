import CNSAV.PhaseKernel
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! Finiteness and positivity of the unit-frequency integral in the fractional Fourier identity. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
open scoped FourierTransform ComplexConjugate
namespace Potential
variable {x y z p t ξ : Plane} {a b c r s d A B C M : ℝ}
    {f g : SchwartzMap Plane ℂ} {φ ψ : Plane → ℝ} {v w : Whole Plane} {j : Fin 2}

/-- At a unit frequency the phase defect is bounded by the same
rational profile as the quadratic interpolation functional. -/
theorem mode_majorant (r : ℝ) (hξ : ‖ξ‖=1) (p : Plane) :
    mode r ξ p ≤ ((4*Real.pi)^2+4)*damping r ‖p‖ := by
  rw [mode,damping,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  have ha := pow_le_pow_left₀ (norm_nonneg _) (defect_unit hξ p) 2
  have hb := pow_le_pow_left₀ (norm_nonneg _) (defect_two p ξ) 2
  linarith only [ha,mul_le_mul_of_nonneg_right hb (sq_nonneg ‖p‖)]

/-- Measurability in frequency and displacement, including the diagonal. -/
theorem mode_measurable (r : ℝ) :
    Measurable (fun y : Plane × Plane => mode r y.1 y.2) := by
  have h : Continuous (fun y : Plane × Plane => defect y.2 y.1) :=
    continuous_const.sub (wave_continuous.comp (continuous_snd.inner continuous_fst).neg)
  exact (h.norm.measurable.pow_const _).div (measurable_snd.norm.pow_const _)

set_option maxHeartbeats 900000 in
/-- Measurability of a section at fixed frequency. -/
theorem mode_section (r : ℝ) (ξ : Plane) : Measurable (mode r ξ) := by
  have he : Measurable (fun p : Plane => (ξ,p)) := measurable_const.prodMk measurable_id
  exact ((mode_measurable r).comp he : Measurable ((fun y : Plane × Plane => mode r y.1 y.2) ∘ (fun p : Plane => (ξ,p))))

/-- Integrability of the weighted phase defect for any unit frequency. -/
theorem mode_unit (hr : r ∈ Ioo (0:ℝ) 1) (hξ : ‖ξ‖=1) :
    Integrable (mode r ξ) := by
  have hm := mode_section r ξ
  refine ((damping_integrable hr).const_mul ((4*Real.pi)^2+4)).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards with p
  rw [Real.norm_of_nonneg (by unfold mode; positivity)]
  exact mode_majorant _ hξ _

/-- The fixed factor relating squared intrinsic and homogeneous Fourier norms. -/
noncomputable def unitFactor (r : ℝ) := ∫ p, mode r (axis 0) p

/-- A half-period displacement gives a nonempty open set of positive energy. -/
theorem unit_pos (hr : r ∈ Ioo (0:ℝ) 1) : 0 < unitFactor r := by
  have hx : ‖axis 0‖=1 := by simp [axis]
  let p : Plane := (1/2:ℝ) • axis 0
  have he : defect p (axis 0) ≠ 0 := by
    intro h
    have h₁ := congrArg Complex.re (sub_eq_zero.mp h)
    have h₂ : ⟪p,axis 0⟫=1/2 := by
      unfold p
      rw [real_inner_smul_left,real_inner_self_eq_norm_sq,hx]
      norm_num
    rw [wave_real,h₂,show 2*Real.pi* -(1/2) = -Real.pi by ring,
      Real.cos_neg,Real.cos_pi,Complex.one_re] at h₁
    norm_num at h₁
  have hc : Continuous (fun z => defect z (axis 0)) :=
    continuous_const.sub (wave_continuous.comp (continuous_id.inner continuous_const).neg)
  have hm : 0 ≤ mode r (axis 0) := fun p => by
    change 0 ≤ mode r (axis 0) p
    unfold mode
    positivity
  rw [unitFactor,integral_pos_iff_support_of_nonneg hm (mode_unit hr hx)]
  refine lt_of_lt_of_le (IsOpen.measure_pos volume (isOpen_ne_fun hc continuous_const)
    (show {z | defect z (axis 0) ≠ 0}.Nonempty from ⟨p,he⟩)) (measure_mono ?_)
  intro z hz
  have hn : z ≠ 0 := by
    rintro rfl
    exact hz (by simp [defect,wave])
  exact div_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr hn) _).ne'

end Potential

end CNSAV.Domain
