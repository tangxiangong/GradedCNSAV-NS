import CNSAV.DefectSlope
import CNSAV.SpectralPair
import CNSAV.ShiftEnergy

/-! Gradient control of the first frequency moment for each real vector component. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
open scoped FourierTransform ComplexConjugate
namespace Potential
variable {x y z p t ξ : Plane} {a b c r s d A B C M : ℝ}
    {f g : SchwartzMap Plane ℂ} {φ ψ : Plane → ℝ} {v w : Whole Plane} {j : Fin 2}
variable {F H : Fin 2 → SchwartzMap Plane ℂ} {u : Plane → Plane} {i : Fin 2}

/-- Each component gap is controlled by the translation modulus of the full vector. -/
theorem Represents.gap_le (hv : Represents v F) (i : Fin 2) (p : Plane) :
    gap (F i) p ≤ Upper.modulus v p := by
  have hn (j : Fin 2) : 0 ≤ gap (F j) p := integral_nonneg (fun _ => sq_nonneg _)
  rw [hv.shift]
  fin_cases i
  · exact le_add_of_nonneg_right (hn 1)
  · exact le_add_of_nonneg_left (hn 0)

/-- First-order translation control bounds all component difference quotients. -/
theorem Represents.gradient_gap (hv : Represents v F) (hx : v ∈ wholeFirst.space)
    (i j : Fin 2) (hs : 0 < s) : gap (F i) (s • axis j) ≤ s^2*‖wholeGradient v‖^2 := by
  apply (hv.gap_le i _).trans
  rw [Upper.modulus,← l2_square (Upper.delta_mem v _),Upper.delta_eq,← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  simpa [norm_smul,Real.norm_of_nonneg hs.le,axis] using
    shift_bound first_core hx (-(s • axis j))

/-- Splitting the radial moment into its two directions and taking a
separate Fatou limit in each direction requires only one weak derivative. -/
theorem Represents.first (hv : Represents v F) (hx : v ∈ wholeFirst.space) (i : Fin 2) :
    moment 1 (F i) ≤ 2*‖wholeGradient v‖^2 := by
  have hi (j : Fin 2) := directional (sq_nonneg _) j
    (fun _ hs => hv.gradient_gap hx i j hs)
  have he (ξ : Plane) : ‖ξ‖^(2*(1:ℝ))=(ξ 0)^2+(ξ 1)^2 := by
    rw [mul_one,Real.rpow_two,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
    simp [Real.norm_eq_abs]
  unfold moment
  simp_rw [he,add_mul]
  rw [integral_add (hi 0).1 (hi 1).1,two_mul]
  exact add_le_add (hi 0).2 (hi 1).2

end Potential

end CNSAV.Domain
