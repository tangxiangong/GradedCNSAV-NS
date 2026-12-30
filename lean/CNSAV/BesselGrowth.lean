import CNSAV.BesselSymbol

/-! Temperate growth at all derivative orders and invariance of the Schwartz class. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
open scoped FourierTransform ComplexConjugate
namespace Potential
variable {x y z p t ξ : Plane} {a b c r s d A B C M : ℝ}
    {f g : SchwartzMap Plane ℂ} {φ ψ : Plane → ℝ} {v w : Whole Plane} {j : Fin 2}

/-- Polynomial control uniform through the specified derivative order.
The induction applies at every lowered exponent at once. -/
theorem symbol_estimates (ha : a ≤ 1) (n : ℕ) :
    ∃ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i ≤ n, ∀ ξ,
      ‖iteratedFDeriv ℝ i (symbol a) ξ‖ ≤ C*(1+‖ξ‖)^k := by
  induction n generalizing a with
  | zero =>
    refine ⟨2,1,zero_le_one,?_⟩
    intro i hi ξ
    rw [Nat.eq_zero_of_le_zero hi,norm_iteratedFDeriv_zero,one_mul]
    exact symbol_bound ha ξ
  | succ n ih =>
    obtain ⟨k,C,hc,h⟩ := ih (a := a-1) (by linarith)
    obtain ⟨l,B,hb,hl⟩ := (linear a).hasTemperateGrowth.norm_iteratedFDeriv_le_uniform_aux n
    let D := ((n:ℝ)+1)*2^n*C*B
    have hd : 0 ≤ D := by unfold D; positivity
    refine ⟨k+l+2,1+D,by positivity,?_⟩
    intro i hi ξ
    have hx : 1 ≤ 1+‖ξ‖ := le_add_of_nonneg_right (norm_nonneg _)
    cases i with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      apply (symbol_bound ha ξ).trans
      exact (pow_le_pow_right₀ hx (by omega : 2 ≤ k+l+2)).trans
        (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right hd))
    | succ i =>
      apply (next_bound (Nat.le_of_succ_le_succ hi) hc hb h hl ξ).trans
      exact mul_le_mul (le_add_of_nonneg_left zero_le_one)
        (pow_le_pow_right₀ hx (by omega : k+l ≤ k+l+2)) (by positivity) (by positivity)

/-- The symbol is a Schwartz multiplier in the sense of mathlib. -/
theorem temperate (ha : a ≤ 1) : Function.HasTemperateGrowth (symbol a) := by
  refine ⟨symbol_smooth a,?_⟩
  intro n
  obtain ⟨k,C,_,h⟩ := symbol_estimates ha n
  exact ⟨k,C,h n le_rfl⟩

/-- Multiply a frequency-side Schwartz function by a real positive power. -/
noncomputable def times (ha : a ≤ 1) (f : SchwartzMap Plane ℂ) : SchwartzMap Plane ℂ :=
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ).flip (temperate ha) f

/-- Evaluation of the multiplier, with the real weight embedded in the scalars. -/
theorem times_apply (ha : a ≤ 1) (f : SchwartzMap Plane ℂ) (ξ : Plane) :
    times ha f ξ=(symbol a ξ : ℂ)*f ξ := by
  change symbol a ξ • f ξ=_
  exact Complex.real_smul

end Potential

end CNSAV.Domain
