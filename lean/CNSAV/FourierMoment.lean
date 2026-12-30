import CNSAV.BesselGrowth
import CNSAV.ScaledDifferences
import Mathlib.Analysis.MeanInequalitiesPow

/-! Squared Bessel weights and finite fractional moments of Schwartz amplitudes. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
open scoped FourierTransform ComplexConjugate
namespace Potential
variable {x y z p t ξ : Plane} {a b c r s d A B C M : ℝ}
    {f g : SchwartzMap Plane ℂ} {φ ψ : Plane → ℝ} {v w : Whole Plane} {j : Fin 2}

/-- Fractional moment of the squared amplitude, with the plane frequency
normalization of the potential. -/
noncomputable def moment (r : ℝ) (f : SchwartzMap Plane ℂ) :=
  ∫ ξ, ‖ξ‖^(2*r)*‖f ξ‖^2

/-- Nonnegativity holds also at zero frequency. -/
theorem moment_nonneg (r : ℝ) (f : SchwartzMap Plane ℂ) : 0 ≤ moment r f :=
  integral_nonneg (by intro; positivity)

/-- Squaring a Bessel multiplier of exponent r/2 gives exponent r. -/
theorem times_square (ha : r/2 ≤ 1) (f : SchwartzMap Plane ℂ) (ξ : Plane) :
    ‖times ha f ξ‖^2=symbol r ξ*‖f ξ‖^2 := by
  rw [times_apply,norm_mul,mul_pow,Complex.norm_real,Real.norm_of_nonneg
    (show 0 ≤ symbol (r/2) ξ by unfold symbol; positivity),symbol,symbol,
    ← Real.rpow_mul_natCast (by positivity)]
  norm_num

/-- The inhomogeneous symbol bounds the homogeneous moment pointwise. -/
theorem symbol_lower (hr : 0 ≤ r) (ξ : Plane) : ‖ξ‖^(2*r) ≤ symbol r ξ := by
  rw [symbol,show (2:ℝ)=((2:ℕ):ℝ) by norm_num,Real.rpow_natCast_mul (norm_nonneg _)]
  exact Real.rpow_le_rpow (by positivity) (le_add_of_nonneg_left zero_le_one) hr

/-- Concavity gives the reverse estimate with an additional mass term. -/
theorem symbol_upper (hr : r ∈ Icc (0:ℝ) 1) (ξ : Plane) : symbol r ξ ≤ 1+‖ξ‖^(2*r) := by
  rw [symbol,show (2:ℝ)=((2:ℕ):ℝ) by norm_num,Real.rpow_natCast_mul (norm_nonneg _)]
  simpa only [Real.one_rpow] using
    Real.rpow_add_le_add_rpow zero_le_one (sq_nonneg ‖ξ‖) hr.1 hr.2

/-- A Schwartz amplitude has integrable squared modulus. -/
theorem finite_mass (f : SchwartzMap Plane ℂ) : Integrable (fun ξ => ‖f ξ‖^2) :=
  mass_integrable (f.memLp 2 volume)

/-- Fractional moments through order one are absolutely integrable. -/
theorem finite_moment (hr : r ∈ Icc (0:ℝ) 1) (f : SchwartzMap Plane ℂ) :
    Integrable (fun ξ => ‖ξ‖^(2*r)*‖f ξ‖^2) := by
  have ha : r/2 ≤ 1 := by linarith [hr.2]
  refine (finite_mass (times ha f)).mono' ?_ ?_
  · exact ((measurable_id.norm.pow_const _).mul
      (f.continuous.measurable.norm.pow_const _)).aestronglyMeasurable
  filter_upwards with ξ
  rw [times_square,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (symbol_lower hr.1 ξ) (sq_nonneg _)

end Potential

end CNSAV.Domain
