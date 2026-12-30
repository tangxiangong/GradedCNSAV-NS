import CNSAV.FourierPotential
import Mathlib.Analysis.Distribution.FourierSchwartz
import Mathlib.Data.Nat.Choose.Bounds

/-! Smoothness and differentiation of the real inhomogeneous Bessel multiplier. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
open scoped FourierTransform ComplexConjugate
namespace Potential
variable {x y z p t ξ : Plane} {a b c r s d A B C M : ℝ}
    {f g : SchwartzMap Plane ℂ} {φ ψ : Plane → ℝ} {v w : Whole Plane} {j : Fin 2}

/-- Power of the positive base, before the choice of the half order. -/
noncomputable def symbol (a : ℝ) (ξ : Plane) : ℝ := (1+‖ξ‖^2)^a

/-- The inhomogeneous symbol has no singularity at the origin. -/
theorem symbol_smooth (a : ℝ) : ContDiff ℝ ∞ (symbol a) :=
  ((contDiff_const (c := (1:ℝ))).add (contDiff_norm_sq ℝ (E := Plane))).rpow_const_of_ne (fun _ => by positivity)

/-- Elementary bound including all negative exponents that occur after differentiation. -/
theorem symbol_bound (ha : a ≤ 1) (ξ : Plane) : ‖symbol a ξ‖ ≤ (1+‖ξ‖)^2 := by
  rw [symbol,Real.norm_of_nonneg (by positivity)]
  apply (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg _)) ha).trans
  rw [Real.rpow_one]
  nlinarith [norm_nonneg ξ]

/-- The linear factor in the derivative of the symbol. -/
noncomputable def linear (a : ℝ) : Plane →L[ℝ] Plane →L[ℝ] ℝ :=
  (2*a) • innerSL ℝ

/-- The remaining factor in the derivative has the exponent lowered by one. -/
theorem symbol_derivative (a : ℝ) :
    fderiv ℝ (symbol a) = fun ξ => symbol (a-1) ξ • linear a ξ := by
  funext ξ
  have h := (hasStrictFDerivAt_norm_sq ξ).hasFDerivAt.const_add (1 : ℝ)
  have ht := h.rpow_const (p := a) (Or.inl (by positivity))
  unfold symbol
  rw [ht.fderiv,linear,ContinuousLinearMap.smul_apply]
  ext v
  simp [ContinuousLinearMap.smul_apply]
  ring

/-- Product-rule bound for the next derivative, assuming uniform
polynomial bounds through order `n` on the two factors. -/
theorem next_bound {n k l i : ℕ} (hi : i ≤ n) (hc : 0 ≤ C) (hb : 0 ≤ B)
    (h : ∀ m ≤ n, ∀ ξ, ‖iteratedFDeriv ℝ m (symbol (a-1)) ξ‖ ≤ C*(1+‖ξ‖)^k)
    (hl : ∀ m ≤ n, ∀ ξ, ‖iteratedFDeriv ℝ m (linear a) ξ‖ ≤ B*(1+‖ξ‖)^l)
    (ξ : Plane) :
    ‖iteratedFDeriv ℝ (i+1) (symbol a) ξ‖ ≤
      (((n:ℝ)+1)*2^n*C*B)*(1+‖ξ‖)^(k+l) := by
  rw [← norm_iteratedFDeriv_fderiv,symbol_derivative]
  have hu := norm_iteratedFDeriv_smul_le (symbol_smooth (a-1)) (linear a).contDiff ξ
    (n := i) (mod_cast le_top)
  apply hu.trans
  calc
    _ ≤ ∑ _j ∈ Finset.range (i+1), (2:ℝ)^n*(C*(1+‖ξ‖)^k)*(B*(1+‖ξ‖)^l) := by
      apply Finset.sum_le_sum
      intro j hj
      have hm : (i.choose j:ℝ) ≤ (2:ℝ)^n := by
        exact_mod_cast (Nat.choose_le_two_pow i j).trans (Nat.pow_le_pow_right (by decide) hi)
      have hij := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      exact mul_le_mul (mul_le_mul hm (h _ (hij.trans hi) _) (norm_nonneg _) (by positivity))
        (hl _ ((Nat.sub_le i j).trans hi) _) (norm_nonneg _) (by positivity)
    _ = (((i:ℝ)+1)*2^n*C*B)*(1+‖ξ‖)^(k+l) := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,pow_add]
      ring
    _ ≤ _ := by gcongr

end Potential

end CNSAV.Domain
