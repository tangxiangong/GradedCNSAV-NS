import CNSAV.FirstLow
import CNSAV.SmoothingKey

/-! Convergence of positive-scale mollifications in the full intrinsic fractional norm. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace Upper
variable {r s d M C : ℝ} {p t : Plane} {k : Plane → ℝ} {x y : Whole Plane}
open Scale

/-- Dominated convergence applies in the quadratic K integral because
the same approximation is bounded on both integer endpoints. -/
theorem budget_limit (hr : r ∈ Ioo (0:ℝ) 1) (hx : x ∈ (wholeLow r).space) :
    Tendsto (fun s => ∫ d in Ioi (0:ℝ),
        wholeCouple.integrand (regularize Plane s x-x) r d)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨_,_,h⟩ := plane_budget hr
  have hg := (h _ hx).1.const_mul ((2:ℝ)^2)
  have ht : Tendsto (fun s => ∫ d in Ioi (0:ℝ),
      wholeCouple.integrand (regularize Plane s x-x) r d)
      (𝓝[>] 0) (𝓝 (∫ _ in Ioi (0:ℝ), (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun s => wholeCouple.measurable _ r) ?_ hg
      (Eventually.of_forall (key_limit x r))
    filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with d hd
    rw [Real.norm_of_nonneg (show 0 ≤ wholeCouple.integrand (regularize Plane s x-x) r d
      from mul_nonneg (weight_nonneg r hd) (wholeCouple.nonneg _ _))]
    exact regular_majorant hs x r hd
  rwa [integral_zero] at ht

/-- Convergence in the intrinsic fractional norm for every low-order
input. The term with zero-order mass converges independently. -/
theorem regular_low (hr : r ∈ Ioo (0:ℝ) 1) (hx : x ∈ (wholeLow r).space) :
    Tendsto (fun s => (wholeLow r).size (regularize Plane s x-x)) (𝓝[>] 0) (𝓝 0) := by
  let y := fun s => regularize Plane s x-x
  let J := fun s => ∫ d in Ioi (0:ℝ), wholeCouple.integrand (y s) r d
  have hn := circleFactor_nonneg
  have hj : Tendsto J (𝓝[>] 0) (𝓝 0) := budget_limit hr hx
  have hi : Tendsto (fun s => Real.sqrt (8*(circleFactor*J s))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero,Real.sqrt_zero] using
      ((hj.const_mul circleFactor).const_mul 8).sqrt
  have h₁ : Tendsto (fun s => ‖(jump_graph Plane volume r).map (y s)‖)
      (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun s => norm_nonneg _) ?_ hi
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hm : y s ∈ (wholeLow r).space :=
      (wholeLow r).space.sub_mem (first_low hr (by
        rw [regularize_eq (show 0 < s from hs)]
        exact ((scaled_density hs).gradient x).1)).1 hx
    have hp : 0 ≤ J s := setIntegral_nonneg measurableSet_Ioi
      (fun d hd => mul_nonneg (weight_nonneg r hd) (wholeCouple.nonneg _ _))
    obtain ⟨_,_,h⟩ := plane_budget hr
    have hb : wholeCouple.Budget (y s) r (Real.sqrt (J s)) :=
      ⟨(h _ hm).1,(Real.sq_sqrt hp).ge⟩
    have he := (plane_jump hb).2
    rw [Real.sq_sqrt hp] at he
    exact Real.le_sqrt_of_sq_le he
  have h₂ := (tendsto_iff_norm_sub_tendsto_zero.mp (regularize_limit x)).add h₁
  rw [add_zero] at h₂
  exact h₂

end Upper

end CNSAV.Domain
