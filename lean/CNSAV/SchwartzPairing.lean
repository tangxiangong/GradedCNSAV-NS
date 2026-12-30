import CNSAV.FourierWave

/-! Plancherel proved by Fubini and Fourier inversion on reciprocal integrable pairs. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
open scoped FourierTransform ComplexConjugate
namespace Potential
variable {x y z p t ξ : Plane} {a b c r s d A B C M : ℝ}
    {f g : SchwartzMap Plane ℂ} {φ ψ : Plane → ℝ} {v w : Whole Plane} {j : Fin 2}
variable {F H : Plane → ℂ}

/-- Absolute integrability for exchanging the variables of a Fourier pairing. -/
theorem pairing_integrable (hF : Integrable F) (hH : Integrable H) :
    Integrable (fun p : Plane × Plane => wave ⟪p.1,p.2⟫*F p.2*conj (H p.1))
      (volume.prod volume) := by
  have hc : Continuous (fun p : Plane × Plane => wave ⟪p.1,p.2⟫) :=
    wave_continuous.comp (continuous_fst.inner continuous_snd)
  refine (hH.norm.mul_prod hF.norm).mono' ?_ ?_
  · exact (hc.aestronglyMeasurable.mul hF.1.comp_snd).mul
      (Complex.continuous_conj.comp_aestronglyMeasurable hH.1.comp_fst)
  · filter_upwards with p
    simp [wave_norm,mul_comm]

/-- Adjointness of the two signs in the complex Fourier transform on integrable functions. -/
theorem pairing (hF : Integrable F) (hH : Integrable H) :
    (∫ z, 𝓕⁻ F z*conj (H z)) = ∫ ξ, F ξ*conj (𝓕 H ξ) := by
  simp_rw [inverse_eq,← integral_mul_const]
  rw [integral_integral_swap (f := fun z ξ => wave ⟪z,ξ⟫*F ξ*conj (H z))
    (pairing_integrable hF hH)]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [forward_eq,← integral_conj,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [map_mul,wave_neg,starRingEnd_self_apply]
  ring

/-- Plancherel on an integrable Fourier pair, stated for the real square integrals. -/
theorem plancherel (hF : Integrable F) (hH : Integrable H)
    (hf : 𝓕 H=F) (hg : 𝓕⁻ F=H) :
    (∫ z, ‖H z‖^2) = ∫ ξ, ‖F ξ‖^2 := by
  have he := pairing hF hH
  simp only [hf,hg,Complex.mul_conj,Complex.normSq_eq_norm_sq,integral_complex_ofReal] at he
  exact Complex.ofReal_injective he

/-- Inverse transform within the Schwartz space. -/
noncomputable def back (f : SchwartzMap Plane ℂ) :=
  (SchwartzMap.fourierTransformCLE ℂ).symm f

/-- The Schwartz inverse agrees with the signed integral. -/
theorem back_eq (f : SchwartzMap Plane ℂ) : ⇑(back f)=𝓕⁻ f :=
  SchwartzMap.fourierTransformCLE_symm_apply _ _

/-- Fourier inversion on the Schwartz space, with the inverse taken first. -/
theorem forward_back (f : SchwartzMap Plane ℂ) : 𝓕 (back f) = f := by
  rw [← SchwartzMap.fourierTransformCLE_apply ℂ,back,ContinuousLinearEquiv.apply_symm_apply]

/-- The inverse transform has exactly the input mass. -/
theorem back_square (f : SchwartzMap Plane ℂ) :
    (∫ z, ‖back f z‖^2)=∫ ξ, ‖f ξ‖^2 :=
  plancherel f.integrable (back f).integrable (forward_back _) (back_eq _).symm

end Potential

end CNSAV.Domain
