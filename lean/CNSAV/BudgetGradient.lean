import CNSAV.BudgetInterior
import CNSAV.GradientInterpolation

/-! The order-shifted interpolation lower estimate from the two unrestricted columns. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric Scale
namespace Increment
variable {r d A C m : ℝ} {u v w : Velocity Ω} {j : Fin 2}
    {x y z : Plane} {f : Plane → Plane} {X Y : Whole Plane}

/-- Every splitting in the full first and second spaces provides an
admissible splitting of each first derivative in the mass and H¹ couple. -/
theorem derivative_budget (h : (ordinaryCouple Ω).Budget u r C) (j : Fin 2) :
    (lowCouple (sobolev Ω r)).Budget (derivative Ω j u) r C := by
  rw [← one_mul C]
  apply h.transfer one_pos
  intro d _ v hv
  have hm : v ∈ fullSecond Ω := hv
  have hj : derivative Ω j v ∈ first Ω :=
    (Submodule.mem_iInf (fun k => (first Ω).comap (derivative Ω k))).mp hm.2 j
  refine ⟨derivative Ω j v,hj,Couple.cost_le (norm_nonneg _) ((firstClass Ω).nonneg _) ?_ ?_⟩
  · rw [one_mul,← map_sub]
    exact (derivative_bound _ _).trans (le_add_of_nonneg_left (norm_nonneg _))
  · rw [one_mul]
    exact derivative_first _ _

/-- The norm of a tensor jump is bounded by the sum of the two column
norms. This assembly uses the same representatives as the integer gradients. -/
theorem tensor_budget (h : (ordinaryCouple Ω).Budget u r C) (hr : r ∈ Ioo (0:ℝ) 1)
    (hc : 0 ≤ C) :
    grad Ω u ∈ (fractionalClass Tensor (area Ω) r).space ∧
    (fractionalClass Tensor (area Ω) r).size (grad Ω u) ≤ 2*(lowerCost r*C) := by
  let D := fractionalClass Tensor (area Ω) r
  have hi (j) := lower_budget hr hc (derivative_budget h j)
  have he (j) := fractional_contract (v := derivative Ω j u) (r := r)
    (injectColumn j) (fun v => (injectColumn_norm _ _).le) (hi j).1
  have hm := D.space.add_mem (he 0).1 (he 1).1
  have hb := (D.add _ (he 0).1 _ (he 1).1).trans (add_le_add
    ((he 0).2.trans (hi 0).2) ((he 1).2.trans (hi 1).2))
  have eq : (injectColumn 0).compLp (derivative Ω 0 u)+
      (injectColumn 1).compLp (derivative Ω 1 u)=grad Ω u := columns_sum _
  rw [eq] at hm hb
  rw [two_mul]
  exact ⟨hm,hb⟩

/-- Uniform coefficient for H¹ to H² interpolation at the given order. -/
noncomputable def higherCost (r : ℝ) := massFactor r+2*lowerCost r

/-- Interpolation in unrestricted sum norms gives exactly the intrinsic H^(1+r)
regularity used by the Stokes lift. -/
theorem higher_budget (hu : u ∈ first Ω) (hr : r ∈ Ioo (0:ℝ) 1)
    (hc : 0 ≤ C) (h : (ordinaryCouple Ω).Budget u r C) :
    u ∈ (sobolev Ω r).high.space ∧ (sobolev Ω r).high.size u ≤ higherCost r*C := by
  obtain ⟨hm,hb⟩ := tensor_budget h hr hc
  have h₀ := h.mass hr hc (norm_nonneg u) (fun z _ =>
    (norm_le_norm_sub_add u z).trans (add_le_add
      (show ‖u-z‖ ≤ firstNorm (u-z) from le_add_of_nonneg_right (norm_nonneg _)) (strong_lower z)))
  rw [higherCost,add_mul,mul_assoc]
  exact ⟨⟨hu,hm⟩,add_le_add h₀ hb⟩

end Increment

end CNSAV.Domain
