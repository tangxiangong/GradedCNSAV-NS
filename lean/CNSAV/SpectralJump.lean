import CNSAV.FourierTranslation
import CNSAV.ModeScaling
import CNSAV.FourierMoment

/-! Fractional difference identity on complex Schwartz components, including absolute convergence. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
open scoped FourierTransform ComplexConjugate
namespace Potential
variable {x y z p t ξ : Plane} {a b c r s d A B C M : ℝ}
    {f g : SchwartzMap Plane ℂ} {φ ψ : Plane → ℝ} {v w : Whole Plane} {j : Fin 2}

/-- Squared difference of a single inverse transform at a displacement. -/
noncomputable def gap (f : SchwartzMap Plane ℂ) (p : Plane) :=
  ∫ z, ‖back f z-back f (z-p)‖^2

/-- Nonnegative frequency-displacement kernel in the Plancherel formula. -/
noncomputable def density (r : ℝ) (f : SchwartzMap Plane ℂ) (ξ p : Plane) :=
  mode r ξ p*‖f ξ‖^2

/-- The frequency slice integral is exactly a multiple of the fractional weight. -/
theorem density_integral (hr : r ∈ Ioo (0:ℝ) 1) (f : SchwartzMap Plane ℂ) (ξ : Plane) :
    (∫ p, density r f ξ p)=unitFactor r*(‖ξ‖^(2*r)*‖f ξ‖^2) := by
  unfold density
  rw [integral_mul_const,(mode_integral hr ξ).2,mul_assoc]

/-- Integrability on the product space justifies the exchange in the fractional identity. -/
theorem density_finite (hr : r ∈ Ioo (0:ℝ) 1) (f : SchwartzMap Plane ℂ) :
    Integrable (Function.uncurry (density r f)) (volume.prod volume) := by
  have hm : Measurable (Function.uncurry (density r f)) :=
    (mode_measurable r).mul ((f.continuous.measurable.comp measurable_fst).norm.pow_const _)
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall fun ξ => ((mode_integral hr ξ).1).mul_const (‖f ξ‖^2),?_⟩
  apply ((finite_moment ⟨hr.1.le,hr.2.le⟩ f).const_mul (unitFactor r)).congr
  filter_upwards with ξ
  rw [← density_integral hr]
  apply integral_congr_ae
  filter_upwards with p
  symm
  exact Real.norm_of_nonneg (by unfold Function.uncurry density mode; positivity)

/-- Plancherel at every displacement identifies the spatial slice. -/
theorem density_slice (r : ℝ) (f : SchwartzMap Plane ℂ) (p : Plane) :
    gap f p/‖p‖^(2+2*r) = ∫ ξ, density r f ξ p := by
  rw [gap,difference_square,← integral_div]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [density,mode,div_mul_eq_mul_div]

/-- Squared intrinsic seminorm of the inverse transform with the exact
normalization constant for the chosen Fourier convention. -/
theorem spectral_jump (hr : r ∈ Ioo (0:ℝ) 1) (f : SchwartzMap Plane ℂ) :
    Integrable (fun p => gap f p/‖p‖^(2+2*r)) ∧
    (∫ p, gap f p/‖p‖^(2+2*r))=unitFactor r*moment r f := by
  have hi := density_finite hr f
  simp_rw [density_slice]
  refine ⟨hi.integral_prod_right,?_⟩
  rw [← integral_integral_swap hi]
  simp_rw [density_integral hr]
  rw [integral_const_mul,moment]

end Potential

end CNSAV.Domain
