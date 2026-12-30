import CNSAV.RealInversion

/-! Equality of the real nested potential in the product rule with the complex Bessel multiplier. -/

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

/-- Real parts commute with the absolutely convergent complex integral. -/
theorem real_integral {F : Plane → ℂ} (h : Integrable F) :
    (∫ ξ, F ξ).re=∫ ξ, (F ξ).re := (integral_re h).symm

/-- The inner cosine integral combines the two phases before taking the real part. -/
theorem cosine (he : ∀ t, f t=(φ t : ℂ)) (z ξ : Plane) :
    (wave ⟪z,ξ⟫*amplitude f ξ).re=∫ t, Real.cos (2*Real.pi*⟪z-t,ξ⟫)*φ t := by
  have h := oscillatory f.integrable (b := fun t => -⟪t,ξ⟫) (by fun_prop)
  rw [amplitude,SchwartzMap.fourierTransformCLE_apply,forward_eq,← integral_const_mul,
    real_integral (h.const_mul _)]
  apply integral_congr_ae
  filter_upwards with t
  rw [← mul_assoc,← wave_add,he,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,wave_real,inner_sub_left,sub_eq_add_neg]

/-- The two integrals use precisely the inhomogeneous symbol and
the positive phase in the inverse transform. -/
theorem scalar (ha : r/2 ≤ 1) (he : ∀ t, f t=(φ t : ℂ)) (z : Plane) :
    (scalarLift r φ z : ℂ) = back (times ha (amplitude f)) z := by
  rw [← ((hermitian he).times ha).real]
  apply congrArg Complex.ofReal
  have hi := oscillatory (times ha (amplitude f)).integrable
    (b := fun ξ => ⟪z,ξ⟫) (by fun_prop)
  rw [back_eq,inverse_eq,real_integral hi,scalarLift]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [times_apply,mul_left_comm,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,cosine he,symbol]

/-- All components of the actual lifted representative are pointwise inverse
transforms even when the input representative is smooth only a.e. -/
theorem vector (ha : r/2 ≤ 1) (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (he : v =ᵐ[volume] u) (j : Fin 2) (z : Plane) :
    (vectorLift r v z j : ℂ)=back (times ha (amplitude (test hu hc j))) z := by
  rw [← scalar ha (test_apply hu hc j)]
  exact congrArg Complex.ofReal (congrFun (lift_component r he j) z)

end Potential

end CNSAV.Domain
