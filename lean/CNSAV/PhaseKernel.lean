import CNSAV.FourierWave
import CNSAV.BudgetPolar

/-! The scalar phase defect and its fractionally weighted radial majorant. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
open scoped FourierTransform ComplexConjugate
namespace Potential
variable {x y z p t ξ : Plane} {a b c r s d A B C M : ℝ}
    {f g : SchwartzMap Plane ℂ} {φ ψ : Plane → ℝ} {v w : Whole Plane} {j : Fin 2}

/-- The phase difference measuring a translated Fourier mode. -/
noncomputable def defect (p ξ : Plane) := 1-wave (-⟪p,ξ⟫)

/-- Squared mode difference divided by the intrinsic spatial weight. -/
noncomputable def mode (r : ℝ) (ξ p : Plane) := ‖defect p ξ‖^2/‖p‖^(2+2*r)

/-- Uniform bound on the phase difference. -/
theorem defect_two (p ξ : Plane) : ‖defect p ξ‖ ≤ 2 := by
  simpa [wave_norm,one_add_one_eq_two] using norm_sub_le (1:ℂ) (wave (-⟪p,ξ⟫))

/-- Linear bound at the origin, extended by the uniform bound at large phase. -/
theorem wave_small (a : ℝ) : ‖1-wave a‖ ≤ 2*‖2*Real.pi*a‖ := by
  by_cases h : ‖2*Real.pi*a‖ ≤ 1
  · rw [norm_sub_rev,wave,Real.fourierChar_apply]
    simpa only [norm_mul,Complex.norm_real,Complex.norm_I,mul_one] using
      Complex.norm_exp_sub_one_le (x := (↑(2*Real.pi*a) : ℂ)*Complex.I)
        (by simpa only [norm_mul,Complex.norm_real,Complex.norm_I,mul_one] using h)
  · apply (norm_sub_le _ _).trans
    rw [norm_one,wave_norm]
    linarith

/-- A unit direction controls the linear phase bound uniformly in length. -/
theorem defect_unit (hξ : ‖ξ‖=1) (p : Plane) :
    ‖defect p ξ‖ ≤ (4*Real.pi)*‖p‖ := by
  apply (wave_small _).trans
  rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ 2*Real.pi),norm_neg]
  have he := norm_inner_le_norm (𝕜 := ℝ) p ξ
  rw [hξ,mul_one] at he
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by positivity))
    zero_le_two).trans_eq (by ring)

/-- The scalar interpolation profile suppresses both the singularity
at the origin and the high-displacement tail. -/
noncomputable def damping (r d : ℝ) := (d^2*1/(1+d^2*1))/d^(2+2*r)

/-- The radial majorant is integrable for exactly the range needed here. -/
theorem damping_integrable (hr : r ∈ Ioo (0:ℝ) 1) :
    Integrable (fun p : Plane => damping r ‖p‖) := by
  apply (integrable_fun_norm_addHaar (volume : Measure Plane) (f := damping r)).mpr
  apply (Scale.scalar_integrable hr zero_lt_one).congr_fun_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with d hd
  have hp : 0 < d := hd
  simp only [Plane,finrank_euclideanSpace_fin,show (2:ℕ)-1=1 by decide,
    pow_one,smul_eq_mul,damping,Scale.weight]
  rw [show -2*r-1=1+ -(2+2*r) by ring,Real.rpow_add hp 1,Real.rpow_one,
    Real.rpow_neg hp.le]
  ring

end Potential

end CNSAV.Domain
