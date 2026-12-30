import CNSAV.BudgetKey
import CNSAV.PairMajorant
import CNSAV.JumpBounds

/-! The interpolation budget controls the actual difference integral of the unrestricted field. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric Scale
namespace Increment
variable {r d A C m : ℝ} {u v w : Velocity Ω} {j : Fin 2}
    {x y z : Plane} {f : Plane → Plane} {X Y : Whole Plane}
open BoundaryStrip

/-- Pull the weighted difference back to the starting point and displacement.
The polar majorant is finite without requiring a zero trace. -/
theorem interior_budget (h : (lowCouple (sobolev Ω r)).Budget u r C) :
    Integrable (differences r (spread Ω Plane u)) ((area Ω).prod (area Ω)) ∧
    interiorEnergy Ω r (spread Ω Plane u) ≤ 8*(circleFactor*C^2) := by
  let L := lowCouple (sobolev Ω r)
  have hi := h.polar.1.const_mul 8
  have he (z : Plane) :
      Integrable (fun x => pair Ω r (spread Ω Plane u) (x,z+x)) ∧
      (∫ x, pair Ω r (spread Ω Plane u) (x,z+x)) ≤ 8*L.planar u r z := by
    simp_rw [pair_formula]
    refine ⟨((motion_integrable u z).integrableOn.integrable_indicator
      (overlap_meas Ω z)).div_const _,?_⟩
    rw [integral_div,integral_indicator (overlap_meas Ω z),Couple.planar,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (motion_key u z r) (by positivity)
  obtain ⟨hj,hb⟩ := pair_majorant (Ω := Ω) (r := r)
    (Lp.stronglyMeasurable (spread Ω Plane u)).measurable hi he
  rw [integral_const_mul] at hb
  exact ⟨hj,hb.trans (mul_le_mul_of_nonneg_left h.polar.2 (by norm_num))⟩

/-- Recovery of the intrinsic Sobolev field and its jump norm. -/
theorem jump_budget (h : (lowCouple (sobolev Ω r)).Budget u r C) :
    u ∈ (fractionalClass Plane (area Ω) r).space ∧
      ‖(jump_graph Plane (area Ω) r).map u‖^2 ≤ 8*(circleFactor*C^2) := by
  obtain ⟨hi,hb⟩ := interior_budget h
  have he : spread Ω Plane u =ᵐ[area Ω] u :=
    EventuallyEq.trans (ae_restrict_of_ae (spread_ae u)) (rep_ae u)
  have hd : differences r (spread Ω Plane u) =ᵐ[(area Ω).prod (area Ω)] differences r u := by
    filter_upwards [jump_congr he r] with p hp
    rw [← jump_sq,← jump_sq,hp]
  have hm : u ∈ (fractionalClass Plane (area Ω) r).space := by
    apply fractional_mem.mpr
    refine (memLp_two_iff_integrable_sq_norm
      (jump_measurable _ (Lp.stronglyMeasurable u)).aestronglyMeasurable).mpr ?_
    exact (hi.congr hd).congr (Eventually.of_forall fun p => (jump_sq _ _ p).symm)
  rw [interiorEnergy,integral_congr_ae hd,← jump_integral hm] at hb
  exact ⟨hm,hb⟩

/-- An explicit coefficient for unrestricted quadratic interpolation
into the intrinsic Sobolev norm. -/
noncomputable def lowerCost (r : ℝ) := massFactor r+Real.sqrt (8*circleFactor)

/-- Lower comparison of the interpolation norm with the intrinsic sum norm. -/
theorem lower_budget (hr : r ∈ Ioo (0:ℝ) 1) (hc : 0 ≤ C)
    (h : (lowCouple (sobolev Ω r)).Budget u r C) :
    u ∈ (sobolev Ω r).low.space ∧ (sobolev Ω r).low.size u ≤ lowerCost r*C := by
  obtain ⟨hm,hb⟩ := jump_budget h
  have h₀ := h.mass hr hc (norm_nonneg u) (fun z _ =>
    (norm_le_norm_sub_add u z).trans (add_le_add le_rfl
      (show ‖z‖ ≤ firstNorm z from le_add_of_nonneg_right (norm_nonneg _))))
  rw [lowerCost,add_mul]
  refine ⟨hm,add_le_add h₀ ?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (mul_nonneg (by norm_num) circleFactor_nonneg),mul_assoc]
  exact hb

end Increment

end CNSAV.Domain
