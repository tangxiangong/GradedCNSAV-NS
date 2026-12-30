import CNSAV.DisplacementClass
import CNSAV.EndpointBudget

/-! Bounded inclusion of unrestricted whole-plane H¹ fields in every intermediate intrinsic class. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace Upper
variable {r s d M C : ℝ} {p t : Plane} {k : Plane → ℝ} {x y : Whole Plane}
open Scale

/-- The endpoint trials give a uniform K estimate with the inhomogeneous
first norm. The zero field needs no nonzero size assumption. -/
theorem first_budget (hr : r ∈ Ioo (0:ℝ) 1) (hx : x ∈ wholeFirst.space) :
    wholeCouple.Budget x r (Real.sqrt (2*normal r)*wholeFirst.size x) := by
  have h₀ (d : ℝ) : wholeCouple.key x d ≤ ‖x‖^2 := by
    simpa [Couple.cost,wholeCouple,wholeFirst] using
      wholeCouple.trial_le x (wholeCouple.high.zero_mem) d
  have hm : ‖x‖ ≤ wholeFirst.size x := le_add_of_nonneg_right (norm_nonneg _)
  rcases (wholeFirst.nonneg x).eq_or_lt with he|hp
  · have hz := norm_le_zero_iff.mp (hm.trans_eq he.symm)
    subst x
    have hk (d) : wholeCouple.key 0 d=0 :=
      le_antisymm (by simpa using h₀ d) (wholeCouple.nonneg _ _)
    have hi : wholeCouple.integrand 0 r = (fun _ => 0) := by
      ext d
      simp [Couple.integrand,hk]
    unfold Couple.Budget
    rw [hi,integral_zero]
    exact ⟨integrable_zero _ _ _,sq_nonneg _⟩
  have h₁ (d) : wholeCouple.key x d ≤ d^2*wholeFirst.size x^2 := by
    simpa [Couple.cost,wholeCouple] using wholeCouple.trial_le x hx d
  have ht := Couple.endpoint hr hp hp
    (fun d => (h₀ d).trans (pow_le_pow_left₀ (norm_nonneg _) hm 2)) h₁
  rw [mul_assoc,← Real.rpow_add hp,sub_add_cancel,Real.rpow_one] at ht
  exact ht

/-- First-order norm coefficient in the full plane. -/
noncomputable def firstCost (r : ℝ) := 1+Real.sqrt (8*circleFactor)*Real.sqrt (2*normal r)

/-- The embedding uses actual distributional derivatives and does not
presuppose a fractional smooth core. -/
theorem first_low (hr : r ∈ Ioo (0:ℝ) 1) (hx : x ∈ wholeFirst.space) :
    x ∈ (wholeLow r).space ∧ (wholeLow r).size x ≤ firstCost r*wholeFirst.size x := by
  obtain ⟨hm,he⟩ := plane_jump (first_budget hr hx)
  rw [firstCost,add_mul,one_mul,mul_assoc]
  refine ⟨hm,add_le_add (show ‖x‖ ≤ wholeFirst.size x from
    le_add_of_nonneg_right (norm_nonneg _)) ?_⟩
  have hn := wholeFirst.nonneg x
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (mul_nonneg (by norm_num) circleFactor_nonneg),mul_assoc]
  exact he

end Upper

end CNSAV.Domain
