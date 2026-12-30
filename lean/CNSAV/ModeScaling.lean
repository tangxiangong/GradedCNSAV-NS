import CNSAV.ModeIntegral
import CNSAV.ScaledMass

/-! Isometry invariance and exact homogeneity of the integrated plane phase defect. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
open scoped FourierTransform ComplexConjugate
namespace Potential
variable {x y z p t ξ : Plane} {a b c r s d A B C M : ℝ}
    {f g : SchwartzMap Plane ℂ} {φ ψ : Plane → ℝ} {v w : Whole Plane} {j : Fin 2}

/-- Orthogonal reflection identifies all unit-frequency integrals. -/
theorem rotate (hξ : ‖ξ‖=1) (r : ℝ) :
    (∫ p, mode r ξ p)=unitFactor r := by
  let R := Submodule.reflection (ℝ ∙ (ξ - axis 0))ᗮ
  have he : R ξ=axis 0 := Submodule.reflection_sub (by simp [hξ,axis])
  symm
  rw [unitFactor,← R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with p
  rw [mode,mode,defect,defect,← he,R.inner_map_map,R.norm_map]

/-- Frequency dilation transfers to the displacement with the full kernel exponent. -/
theorem mode_scale (hs : 0 < s) (r : ℝ) (ξ p : Plane) :
    mode r (s • ξ) p=s^(2+2*r)*mode r ξ (s • p) := by
  rw [mode,mode,defect,defect,real_inner_smul_left,real_inner_smul_right,
    norm_smul,Real.norm_of_nonneg hs.le,Real.mul_rpow hs.le (norm_nonneg _),
    ← mul_div_assoc,mul_div_mul_left _ _ (Real.rpow_pos_of_pos hs _).ne']

/-- The two-dimensional Jacobian cancels exactly two powers of the frequency. -/
theorem integrate_scale (hr : r ∈ Ioo (0:ℝ) 1) (hξ : ‖ξ‖=1) (hs : 0 < s) :
    Integrable (mode r (s • ξ)) ∧
    (∫ p, mode r (s • ξ) p)=unitFactor r*s^(2*r) := by
  have he : mode r (s • ξ) = fun p => s^(2+2*r)*mode r ξ (zoom 0 s p) := by
    funext p
    simpa [zoom] using mode_scale hs r ξ p
  rw [he]
  constructor
  · simpa [zoom] using ((mode_unit hr hξ).comp_smul hs.ne').const_mul (s^(2+2*r))
  · rw [integral_const_mul,zoom_integral _ hs (mode_section _ _).stronglyMeasurable,
      smul_eq_mul,rotate hξ,Real.rpow_add hs,Real.rpow_two]
    field_simp

/-- The integrated fractional multiplier vanishes at zero and is radial off zero. -/
theorem mode_integral (hr : r ∈ Ioo (0:ℝ) 1) (ξ : Plane) :
    Integrable (mode r ξ) ∧ (∫ p, mode r ξ p)=unitFactor r*‖ξ‖^(2*r) := by
  by_cases he : ξ=0
  · have h : 0 < 2*r := mul_pos zero_lt_two hr.1
    have hz : mode r 0 = fun _ => 0 := by funext; simp [mode,defect,wave]
    simp [he,hz,Real.zero_rpow h.ne']
  · have hx := norm_pos_iff.mpr he
    have hu : ‖‖ξ‖⁻¹ • ξ‖=1 := norm_smul_inv_norm he
    simpa only [smul_inv_smul₀ hx.ne'] using integrate_scale hr hu hx

end Potential

end CNSAV.Domain
