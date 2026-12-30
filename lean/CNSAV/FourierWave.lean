import CNSAV.FourierPotential
import Mathlib.Analysis.Distribution.FourierSchwartz

/-! The unit characters, Fourier phases and the real trigonometric convention of the potential. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
open scoped FourierTransform ComplexConjugate
namespace Potential
variable {x y z p t ξ : Plane} {a b c r s d A B C M : ℝ}
    {f g : SchwartzMap Plane ℂ} {φ ψ : Plane → ℝ} {v w : Whole Plane} {j : Fin 2}

/-- The positive Fourier phase in mathlib's convention. -/
noncomputable def wave (t : ℝ) : ℂ := Real.fourierChar t

/-- Plane waves have unit modulus. -/
theorem wave_norm (t : ℝ) : ‖wave t‖=1 := Circle.norm_coe _

/-- The Fourier character is continuous as a complex-valued function. -/
theorem wave_continuous : Continuous wave := by
  unfold wave
  simp_rw [Real.fourierChar_apply]
  fun_prop

/-- Additivity in the phase is multiplication in the target circle. -/
theorem wave_add (a b : ℝ) : wave (a+b) = wave a*wave b := by
  simp [wave,AddChar.map_add_eq_mul]

/-- Negating the phase gives the conjugate. -/
theorem wave_neg (a : ℝ) : wave (-a)=conj (wave a) := by
  rw [wave,AddChar.map_neg_eq_inv,Circle.coe_inv_eq_conj]
  rfl

/-- The real part uses the frequency convention in the paper. -/
theorem wave_real (a : ℝ) : (wave a).re=Real.cos (2*Real.pi*a) := by
  rw [wave,Real.fourierChar_apply,Complex.exp_ofReal_mul_I_re]

/-- Integral formula for the forward transform with complex multiplication. -/
theorem forward_eq (F : Plane → ℂ) (ξ : Plane) :
    𝓕 F ξ=∫ z, wave (-⟪z,ξ⟫)*F z := rfl

/-- Integral formula for the inverse transform with the positive character. -/
theorem inverse_eq (F : Plane → ℂ) (z : Plane) :
    𝓕⁻ F z=∫ ξ, wave ⟪z,ξ⟫*F ξ := by
  rw [Real.fourierIntegralInv_eq]
  exact integral_congr_ae (Eventually.of_forall fun ξ => by change wave ⟪ξ,z⟫*F ξ = wave ⟪z,ξ⟫*F ξ; rw [real_inner_comm])

/-- A unit phase leaves absolute integrability unchanged. -/
theorem oscillatory {F : Plane → ℂ} (h : Integrable F) {b : Plane → ℝ} (hb : Continuous b) :
    Integrable (fun z => wave (b z)*F z) := by
  refine h.norm.mono' ((wave_continuous.comp hb).aestronglyMeasurable.mul h.1) ?_
  filter_upwards with z
  rw [norm_mul,wave_norm,one_mul]

end Potential

end CNSAV.Domain
