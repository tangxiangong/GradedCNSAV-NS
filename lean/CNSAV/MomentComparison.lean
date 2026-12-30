import CNSAV.FourierMoment

/-! Sharp two-sided comparison of the frequency mass and the inhomogeneous multiplier. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
open scoped FourierTransform ComplexConjugate
namespace Potential
variable {x y z p t ξ : Plane} {a b c r s d A B C M : ℝ}
    {f g : SchwartzMap Plane ℂ} {φ ψ : Plane → ℝ} {v w : Whole Plane} {j : Fin 2}

/-- The potential mass dominates both summands of the fractional graph norm. -/
theorem comparison (hr : r ∈ Icc (0:ℝ) 1) (ha : r/2 ≤ 1) (f : SchwartzMap Plane ℂ) :
    massSq f ≤ massSq (times ha f) ∧ moment r f ≤ massSq (times ha f) ∧
    massSq (times ha f) ≤ massSq f+moment r f := by
  have hi := finite_mass (times ha f)
  refine ⟨integral_mono (finite_mass f) hi ?_,integral_mono (finite_moment hr f) hi ?_,?_⟩
  · intro ξ
    simp only [times_square]
    exact le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_rpow
      (le_add_of_nonneg_right (sq_nonneg _)) hr.1)
  · intro ξ
    simp only [times_square]
    exact mul_le_mul_of_nonneg_right (symbol_lower hr.1 _) (sq_nonneg _)
  · unfold massSq moment
    rw [← integral_add (finite_mass f) (finite_moment hr f)]
    apply integral_mono hi ((finite_mass f).add (finite_moment hr f))
    intro ξ
    simp only [times_square]
    simpa only [add_mul,one_mul] using
      mul_le_mul_of_nonneg_right (symbol_upper hr ξ) (sq_nonneg ‖f ξ‖)

/-- The complementary fractional weight of the lifted amplitude is
bounded by the first-order frequency norm of the original input. -/
theorem complement (hr : r ∈ Ioo (0:ℝ) 1) (ha : r/2 ≤ 1) (f : SchwartzMap Plane ℂ) :
    massSq (times ha f) ≤ massSq f+moment 1 f ∧
    moment (1-r) (times ha f) ≤ massSq f+moment 1 f := by
  have hs : 1-r ∈ Icc (0:ℝ) 1 := ⟨by linarith [hr.2],by linarith [hr.1]⟩
  have h₁ := finite_moment (show (1:ℝ) ∈ Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩) f
  unfold massSq moment
  rw [← integral_add (finite_mass f) h₁]
  have he (ξ : Plane) :
      symbol (1-r) ξ*‖times ha f ξ‖^2=‖f ξ‖^2+‖ξ‖^(2*(1:ℝ))*‖f ξ‖^2 := by
    rw [times_square,← mul_assoc,symbol,symbol,← Real.rpow_add (by positivity),
      sub_add_cancel,Real.rpow_one,mul_one,Real.rpow_two,add_mul,one_mul]
  constructor
  · apply integral_mono (finite_mass _) ((finite_mass f).add h₁)
    intro ξ
    simp only [Pi.add_apply,← he]
    exact le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_rpow
      (le_add_of_nonneg_right (sq_nonneg _)) hs.1)
  · apply integral_mono (finite_moment hs _) ((finite_mass f).add h₁)
    intro ξ
    simp only [Pi.add_apply,← he]
    exact mul_le_mul_of_nonneg_right (symbol_lower hs.1 ξ) (sq_nonneg _)

end Potential

end CNSAV.Domain
