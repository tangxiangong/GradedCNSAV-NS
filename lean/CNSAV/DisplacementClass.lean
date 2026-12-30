import CNSAV.ModulusRadius
import CNSAV.BudgetPolar
import CNSAV.CompactApproximation
import CNSAV.OrdinaryPlane

/-! Membership and estimates in the full-plane fractional space from the displacement integral. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace Upper
variable {r s d M C : ℝ} {p t : Plane} {k : Plane → ℝ} {x y : Whole Plane}
open Scale

/-- Full-plane fractional membership from the integrated modulus.
The change of variables is measure preserving in both directions. -/
theorem from_modulus (h : Integrable (fun p => modulus x p/‖p‖^(2+2*r))) :
    x ∈ (wholeLow r).space := by
  let F := differences r x
  let T := fun p : Plane × Plane => (p.2,p.2-p.1)
  have hf : StronglyMeasurable F :=
    (differences_measurable (Lp.stronglyMeasurable x).measurable r).stronglyMeasurable
  have hi : Integrable (F ∘ T) (volume.prod volume) := by
    apply (integrable_prod_iff (hf.comp_measurable displacement.measurable).aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall fun p => ?_,?_⟩
    · simp only [F,Function.comp_apply,differences,sub_sub_cancel]
      exact (mass_integrable (delta_mem x p)).div_const _
    · have hn (p : Plane × Plane) : ‖F p‖=F p :=
        Real.norm_of_nonneg (by unfold F differences; positivity)
      simp only [Function.comp_apply,hn]
      simp only [F,differences,sub_sub_cancel,integral_div]
      exact h
  have hu := (integrable_map_measure hf.aestronglyMeasurable
    displacement.measurable.aemeasurable).mpr hi
  rw [displacement.map_eq] at hu
  apply fractional_mem.mpr
  refine (memLp_two_iff_integrable_sq_norm
    (jump_measurable r (Lp.stronglyMeasurable x)).aestronglyMeasurable).mpr ?_
  exact hu.congr (Eventually.of_forall fun p => (jump_sq _ _ p).symm)

/-- Every H¹ splitting controls the translation difference. Taking
the infimum yields the pointwise quadratic K estimate. -/
theorem modulus_key (x : Whole Plane) (p : Plane) :
    modulus x p ≤ 8*wholeCouple.key x ‖p‖ := by
  rw [modulus,← l2_square (delta_mem x p),delta_eq,← div_le_iff₀' (by norm_num : (0:ℝ)<8)]
  apply wholeCouple.lower
  intro y hy
  let L := shift Plane (-p)
  have hi : ‖x-L x‖ ≤ 2*‖x-y‖+‖p‖*wholeFirst.size y := by
    have hb : ‖x-y-L (x-y)‖ ≤ 2*‖x-y‖ := by
      simpa only [delta_eq] using delta_bound (x-y) p
    have he := shift_bound first_core hy (-p)
    rw [norm_neg] at he
    have ht : ‖wholeGradient y‖ ≤ wholeFirst.size y := le_add_of_nonneg_left (norm_nonneg _)
    rw [show x-L x=x-y-L (x-y)+(y-L y) by rw [map_sub]; abel]
    exact (norm_add_le _ _).trans (add_le_add hb (he.trans
      (mul_le_mul_of_nonneg_left ht (norm_nonneg _))))
  change ‖x-L x‖^2/8 ≤ ‖x-y‖^2+‖p‖^2*wholeFirst.size y^2
  have hh := pow_le_pow_left₀ (norm_nonneg _) hi 2
  nlinarith only [hh,sq_nonneg (2*‖x-y‖-‖p‖*wholeFirst.size y),
    sq_nonneg (‖p‖*wholeFirst.size y)]

/-- The integrated K-functional bounds the jump and guarantees membership. -/
theorem plane_jump (h : wholeCouple.Budget x r C) :
    x ∈ (wholeLow r).space ∧
      ‖(jump_graph Plane volume r).map x‖^2 ≤ 8*(circleFactor*C^2) := by
  have hi := h.polar.1.const_mul (8:ℝ)
  have he (p : Plane) : modulus x p/‖p‖^(2+2*r) ≤ 8*wholeCouple.planar x r p := by
    rw [Couple.planar,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (modulus_key _ _) (by positivity)
  have hm : Integrable (fun p => modulus x p/‖p‖^(2+2*r)) := by
    apply Integrable.mono' hi ((modulus_measurable x).measurable.div
      (measurable_norm.pow_const _)).aestronglyMeasurable
    filter_upwards with p
    rw [Real.norm_of_nonneg (div_nonneg (modulus_nonneg _ _) (by positivity))]
    exact he p
  have hv := from_modulus hm
  refine ⟨hv,?_⟩
  have hg := integral_mono hm hi he
  rw [integral_const_mul,(weighted hv).2] at hg
  exact hg.trans (mul_le_mul_of_nonneg_left h.polar.2 (by norm_num))

end Upper

end CNSAV.Domain
