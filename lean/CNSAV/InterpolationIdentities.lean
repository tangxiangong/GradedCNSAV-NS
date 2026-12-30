import CNSAV.OrderInterpolation
import CNSAV.PolarizedMinimum
import CNSAV.OrderIdentities

/-! The discrete interpolation statement on one and the same finite-dimensional space. -/

namespace CNSAV.Scale
open Set
open scoped RealInnerProductSpace BigOperators

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
    (J : H ≃L[ℝ] V) {s r ℓ p d c : ℝ}
open MeasureTheory Paper
variable {A t γ : ℝ}
open LocalLoad

/-- Exact discrete norms, the full minimum and the integrated
identities on the supplied space. A is a uniform Poincaré constant.
The fractional estimates here cover the full interval (0,1). -/
structure InterpolationIdentities (J : H ≃L[ℝ] V) (A : ℝ) : Prop where
  /-- Integer orders zero through three. -/
  integer : ∀ v, power J 0 v=v ∧ ‖power J 1 v‖=‖J.symm v‖ ∧
    power J 2 v=stokesOperator J v ∧ ‖power J 3 v‖=‖J.symm (stokesOperator J v)‖
  /-- Supremum over nonzero tests and the inverse quadratic form. -/
  dual : ∀ v, ‖power J (-1) v‖=negativeNorm J v ∧
    negativeNorm J v=Real.sqrt (TimeWeightedEnergy.negSq (stokes J) v) ∧
    negativeNorm J v=sSup {a : ℝ | ∃ w : V, w ≠ 0 ∧ a=⟪v,w⟫/‖J.symm w‖} ∧
    negativeNorm J (stokesOperator J v)=‖J.symm v‖ ∧
    ‖J.symm ((stokes J).symm v)‖=negativeNorm J v
  /-- Minimum, commutation, value and variational equation. -/
  minimum : ∀ ℓ d v,
    stokesShift J 1 (d^2) (minimizer J d v)=v ∧
    stokesOperator J (minimizer J d v)=minimizer J d (stokesOperator J v) ∧
    ksq J ℓ d v=⟪power J ℓ (v-minimizer J d v),power J ℓ v⟫ ∧
    (∀ z, ksq J ℓ d v ≤ trial J ℓ d v z) ∧
    (∀ z, trial J ℓ d v z=ksq J ℓ d v ↔ stokesShift J 1 (d^2) z=v) ∧
    ∀ w, ⟪power J ℓ (v-minimizer J d v),power J ℓ w⟫=
      d^2*⟪power J (ℓ+1) (minimizer J d v),power J (ℓ+1) w⟫
  /-- The quadratic and polarized integrals, including integrability. -/
  polarized : ∀ ℓ r, r ∈ Ioo (0:ℝ) 1 → ∀ v w,
    let F := fun d => weight r d*⟪power J ℓ (v-minimizer J d v),power J ℓ w⟫
    ‖fractional J ℓ r v‖^2=(∫ d in Ioi (0:ℝ), weight r d*ksq J ℓ d v) ∧
    IntegrableOn F (Ioi 0) ∧
      (∫ d in Ioi (0:ℝ), F d)=⟪fractional J ℓ r v,fractional J ℓ r w⟫
  /-- Both energy tests use the same normalization. -/
  test : ∀ r, r ∈ Ioo (0:ℝ) 1 → ∀ v f,
    fractional J 0 r (stokesOperator J v)=fractional J 2 r v ∧
    ⟪fractional J 1 r (stokesOperator J v),fractional J 1 r v⟫=‖fractional J 2 r v‖^2 ∧
    ⟪fractional J 1 r f,fractional J 1 r v⟫=
      ⟪fractional J 0 r f,fractional J 0 r (stokesOperator J v)⟫ ∧
    |⟪fractional J 1 r f,fractional J 1 r v⟫| ≤ ‖fractional J 0 r f‖*‖fractional J 2 r v‖
  /-- Pointwise upper and lower controls at any positive length. -/
  bounds : ∀ ℓ r, r ∈ Ioo (0:ℝ) 1 → ∀ d, 0 < d → ∀ v,
    (∀ c ≥ d, ksq J ℓ d v ≤ ksq J ℓ c v) ∧
    ksq J ℓ d v ≤ min (‖power J ℓ v‖^2) (d^2*‖power J (ℓ+1) v‖^2) ∧
    Real.sqrt (ksq J ℓ d v) ≤ d^r*((Real.sqrt (normal r))⁻¹*‖fractional J ℓ r v‖) ∧
    (1 ≤ d → ‖power J ℓ v‖ ≤ (A+1)*Real.sqrt (ksq J ℓ d v)) ∧
    ‖power J ℓ v‖^2 ≤ (‖power J ℓ v‖+d⁻¹*‖power J (ℓ-1) v‖)*Real.sqrt (ksq J ℓ d v)
  /-- The two interpolation inequalities. -/
  between : ∀ ℓ r, r ∈ Ioo (0:ℝ) 1 → ∀ v,
    ‖fractional J ℓ r v‖ ≤ Real.sqrt (normal r)*‖power J ℓ v‖^(1-r)*‖power J (ℓ+1) v‖^r ∧
    ‖power J ℓ v‖ ≤ ‖power J (ℓ-1) v‖^(1-1/(1+r))*
      ((Real.sqrt (normal r))⁻¹*‖fractional J ℓ r v‖)^(1/(1+r))
  /-- Weighted tests with arbitrary positive time and absorption parameter. -/
  weighted : ∀ r, r ∈ Ioo (0:ℝ) 1 → ∀ t, 0 < t → ∀ γ, 0 < γ → ∀ v,
    t*‖J.symm v‖^2 ≤ ‖v‖^2+(normal r)⁻¹*(t^(1+r)*‖fractional J 1 r v‖^2) ∧
    t^r*‖fractional J 1 r v‖^2 ≤ γ*t^(1+r)*‖fractional J 2 r v‖^2+
      youngCoeff (1/(1+r)) (normal r) (γ*normal r)*‖J.symm v‖^2

/-- Assemble the identities at all orders for the original discrete
energy and mass identification, with its Poincaré bound. -/
theorem interpolation_identities (pc : ∀ v : V, ‖v‖ ≤ A*‖J.symm v‖)
    (ha : 0 ≤ A) : InterpolationIdentities J A where
  integer v := ⟨power_zero J v,power_one J v,power_two J v,power_three J v⟩
  dual v := ⟨(power_negative J v).1,(power_negative J v).2,negative_sup J v,
    stiffness_dual J v,inverse_gradient J v⟩
  minimum ℓ d v := ⟨min_eq J d v,commute J d v,minimum_inner J ℓ d v,Scale.minimum J ℓ d v,
    minimum_shift_iff J ℓ d v,minimum_weak J ℓ d v⟩
  polarized ℓ _ hr v w := ⟨fractional_sq J ℓ hr v,fractional_polarization J ℓ hr v w⟩
  test _ hr v f := ⟨by rw [fractional_image,zero_add],interpolation_test J hr v f⟩
  bounds ℓ _ hr d hd v := ⟨fun _ hc => ksq_mono J ℓ v hd.le hc,endpoints J ℓ d v,
    k_gain J ℓ hr hd v,fun h => k_lower J pc ha ℓ h v,balance_trial J ℓ hd v⟩
  between ℓ _ hr v := ⟨fraction_between J ℓ hr v,integer_between J ℓ hr v⟩
  weighted _ hr _ ht _ hg v := ⟨gradient_young J hr ht v,high_young J hr ht hg v⟩

end CNSAV.Scale
