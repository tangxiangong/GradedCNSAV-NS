import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-! Integration in the scale variable for a nonnegative density supported away from zero displacement. -/

namespace CNSAV.Domain
open MeasureTheory Filter Set
open scoped ENNReal

namespace Upper
variable {r : ℝ}
variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [SFinite μ]

/-- Measurable length and energy of a displacement. A zero length
always gives zero energy, including for a measure charging the diagonal. -/
structure Profile (Z : Type*) [MeasurableSpace Z] where
  /-- Length of the displacement. -/
  radius : Z → ℝ
  /-- Unweighted squared difference. -/
  energy : Z → ℝ
  /-- Measurability of the length. -/
  radial : Measurable radius
  /-- Measurability of the squared difference. -/
  measurable : Measurable energy
  /-- Nonnegative lengths. -/
  radius_nonneg : ∀ p, 0 ≤ radius p
  /-- Nonnegative energies. -/
  nonneg : ∀ p, 0 ≤ energy p
  /-- Diagonal cancellation. -/
  zero : ∀ p, radius p=0 → energy p=0

namespace Profile
variable (a : Profile Z)

/-- Energy of the closed sublevel set at the specified radius. -/
noncomputable def ballMass (μ : Measure Z) (d : ℝ) :=
  ∫ p in {p | a.radius p ≤ d}, a.energy p ∂μ

/-- The smoothing weight acting on a single displacement. -/
noncomputable def tail (r : ℝ) (q : Z × ℝ) :=
  {w : Z × ℝ | a.radius w.1 ≤ w.2}.indicator
    (fun w => w.2^(-2*r-3)*a.energy w.1) q

/-- Each displacement contributes once the smoothing radius reaches its length. -/
theorem slice (r : ℝ) (p : Z) :
    (fun d => a.tail r (p,d)) =
    (Ici (a.radius p)).indicator (fun d => d^(-2*r-3)*a.energy p) := by
  ext d
  simp [tail,indicator]

/-- The radial integral recovers the singular two-point power. -/
theorem radius_integral (hr : 0 < r) (p : Z) :
    Integrable (fun d => a.tail r (p,d)) ∧
      (∫ d, a.tail r (p,d)) = (2+2*r)⁻¹*(a.energy p/a.radius p^(2+2*r)) := by
  rw [a.slice,integrable_indicator_iff measurableSet_Ici,integral_indicator measurableSet_Ici,
    integral_Ici_eq_integral_Ioi,integrableOn_Ici_iff_integrableOn_Ioi]
  rcases (a.radius_nonneg p).eq_or_lt with he|hp
  · simp [a.zero p he.symm]
  have ha : -2*r-3 < -1 := by linarith
  refine ⟨(integrableOn_Ioi_rpow_of_lt ha hp).mul_const _,?_⟩
  rw [integral_mul_const,integral_Ioi_rpow_of_lt ha hp,
    show -2*r-3+1= -(2+2*r) by ring,Real.rpow_neg hp.le,neg_div_neg_eq]
  ring

/-- Joint measurability in the displacement and scale. -/
theorem tail_measurable (r : ℝ) : StronglyMeasurable (a.tail r) :=
  ((measurable_snd.pow_const _).mul
    (a.measurable.comp measurable_fst)).stronglyMeasurable.indicator
      (measurableSet_le (a.radial.comp measurable_fst) measurable_snd)

/-- Displacements outside the disk do not contribute, including at negative radii. -/
theorem tail_nonneg (r : ℝ) (q : Z × ℝ) : 0 ≤ a.tail r q := by
  apply indicator_nonneg
  intro w hw
  have hd : 0 ≤ w.2 := (a.radius_nonneg _).trans (show a.radius w.1 ≤ w.2 from hw)
  exact mul_nonneg (Real.rpow_nonneg hd _) (a.nonneg _)

/-- Integration over displacements first preserves the scale power. -/
theorem tail_mass (μ : Measure Z) (r d : ℝ) :
    (∫ p, a.tail r (p,d) ∂μ)=d^(-2*r-3)*a.ballMass μ d := by
  have h : (fun p => a.tail r (p,d)) = {p | a.radius p ≤ d}.indicator
      (fun p => d^(-2*r-3)*a.energy p) := rfl
  rw [h,integral_indicator (measurableSet_le a.radial measurable_const),
    integral_const_mul,ballMass]

/-- Fubini gives the uniform smoothing bound at all positive radii. -/
theorem integrate (hr : 0 < r)
    (hx : Integrable (fun p => a.energy p/a.radius p^(2+2*r)) μ) :
    IntegrableOn (fun d => d^(-2*r-3)*a.ballMass μ d) (Ioi (0:ℝ)) ∧
    (∫ d in Ioi (0:ℝ), d^(-2*r-3)*a.ballMass μ d) ≤
      (2+2*r)⁻¹*(∫ p, a.energy p/a.radius p^(2+2*r) ∂μ) := by
  have hi : Integrable (a.tail r) (μ.prod volume) := by
    apply (integrable_prod_iff (a.tail_measurable r).aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall (fun p => (a.radius_integral hr p).1),?_⟩
    simp only [Real.norm_of_nonneg (a.tail_nonneg _ _),(a.radius_integral hr _).2]
    exact hx.const_mul _
  simp_rw [← a.tail_mass]
  refine ⟨hi.integral_prod_right.integrableOn,?_⟩
  apply (setIntegral_le_integral hi.integral_prod_right
    (Eventually.of_forall fun d => integral_nonneg fun p => a.tail_nonneg _ _)).trans_eq
  rw [← integral_integral_swap (f := fun p d => a.tail r (p,d)) hi]
  simp_rw [(a.radius_integral hr _).2]
  rw [integral_const_mul]

end Profile

end Upper

end CNSAV.Domain
