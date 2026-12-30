import CNSAV.ReferenceExtension
import CNSAV.MassVariance
import Mathlib.MeasureTheory.Integral.Average

/-! A dimension-free comparison with a constant for vector and operator-valued first derivatives. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Whole E} {G : Whole (Plane →L[ℝ] E)}
    {f : Plane → E} {g : Plane → Plane →L[ℝ] E}
    {B : Radii Ω} {x y z : Plane} {r s R M : ℝ}
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
namespace Increment

/-- A diameter bound turns the intrinsic quarter-order energy into a
bound for the integral of all pairwise squared oscillations. -/
noncomputable def diameterWeight (Ω : Polygon) :=
  (diam Ω.region)^(2+2*(1/4:ℝ))

/-- Squared constant for approximation by one fixed value of the field. -/
noncomputable def centerCost (Ω : Polygon) :=
  ((area Ω).real univ)⁻¹* (diameterWeight Ω*(∫ z, radial Ω (1/4) z))

/-- The squared cost of approximation is nonnegative. -/
theorem centerCost_nonneg (Ω : Polygon) : 0 ≤ centerCost Ω :=
  mul_nonneg (inv_nonneg.mpr (area_positive Ω).le)
    (mul_nonneg (Real.rpow_nonneg diam_nonneg _) (integral_nonneg (radial_nonneg _ _)))

omit [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- Removing the singular kernel is valid even on the diagonal. -/
theorem compare_pairs (f : Plane → E) (hx : x ∈ Ω.region) (hy : y ∈ Ω.region) :
    ‖f y-f x‖^2 ≤ diameterWeight Ω*differences (1/4) f (x,y) := by
  by_cases h : x=y
  · simp [h,differences]
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have hd : ‖x-y‖ ≤ diam Ω.region := by
    rw [← dist_eq_norm]
    exact dist_le_diam_of_mem Ω.bounded hx hy
  rw [norm_sub_rev]
  unfold diameterWeight differences
  dsimp only
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hp.le hd (by norm_num)) (sq_nonneg _)

/-- Poincaré approximation by a constant on any fixed polygon. The choice
comes from the scalar average of the squared pair cost, so the target can
carry the operator norm without any Hilbert space identification. -/
theorem center (a : LocalH1 Ω.region f g) :
    ∃ c : E, (∫ y, ‖f y-c‖^2 ∂area Ω) ≤ centerCost Ω*massSq g := by
  obtain ⟨hi,hb⟩ := intrinsic a (show (1/4:ℝ) ∈ Ioo 0 (1/2) by constructor <;> norm_num)
  let D : Plane × Plane → ℝ := fun p => ‖f p.2-f p.1‖^2
  have hd : StronglyMeasurable D :=
    ((a.measurable.stronglyMeasurable.comp_measurable measurable_snd).sub
      (a.measurable.stronglyMeasurable.comp_measurable measurable_fst)).norm.pow _
  have he : D ≤ᵐ[(area Ω).prod (area Ω)] fun p => diameterWeight Ω*differences (1/4) f p := by
    have hm : ∀ᵐ x ∂area Ω, x ∈ Ω.region := ae_restrict_mem Ω.isOpen.measurableSet
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hm,
      Measure.quasiMeasurePreserving_snd.ae hm] with p h₁ h₂
    exact compare_pairs f h₁ h₂
  have hj := hi.const_mul (diameterWeight Ω)
  have hk : Integrable D ((area Ω).prod (area Ω)) := by
    apply hj.mono' hd.aestronglyMeasurable
    filter_upwards [he] with p hp
    rw [Real.norm_of_nonneg (show 0 ≤ D p from sq_nonneg _)]
    exact hp
  have ha : area Ω ≠ 0 := by
    intro h
    have e := area_positive Ω
    simp [h] at e
  obtain ⟨x,hx⟩ := exists_le_average ha hk.integral_prod_left
  rw [average_eq,smul_eq_mul,← integral_prod _ hk] at hx
  have hl := integral_mono_ae hk hj he
  rw [integral_const_mul] at hl
  refine ⟨f x,hx.trans ?_⟩
  rw [centerCost,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hl.trans (mul_le_mul_of_nonneg_left hb
    (Real.rpow_nonneg diam_nonneg _))) (inv_nonneg.mpr (area_positive Ω).le)

end Increment

end CNSAV.Domain
