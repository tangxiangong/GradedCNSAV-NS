import CNSAV.DisplacementClass
import CNSAV.ModulusBudget

/-! Convergence in the real interpolation integral from smoothing on the two endpoints. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace Upper
variable {r s d M C : ℝ} {p t : Plane} {k : Plane → ℝ} {x y : Whole Plane}
open Scale

/-- The error of mollification costs at most twice the mass. -/
theorem regular_mass (hs : 0 < s) (x : Whole Plane) :
    ‖regularize Plane s x-x‖ ≤ 2*‖x‖ := by
  rw [regularize_eq hs,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add ((scaled_density hs).contraction x) le_rfl)

/-- The same uniform operator estimate holds on unrestricted H¹. -/
theorem regular_first (hs : 0 < s) (hx : x ∈ wholeFirst.space) :
    regularize Plane s x-x ∈ wholeFirst.space ∧
      wholeFirst.size (regularize Plane s x-x) ≤ 2*wholeFirst.size x := by
  have a := scaled_density hs
  have hm := (a.gradient x).1
  have hb := a.first hx
  rw [a.weight_one,one_mul] at hb
  rw [regularize_eq hs,sub_eq_add_neg,two_mul]
  refine ⟨wholeFirst.space.add_mem hm (wholeFirst.space.neg_mem hx),
    (wholeFirst.add _ hm _ (wholeFirst.space.neg_mem hx)).trans ?_⟩
  rw [wholeFirst.neg x hx]
  exact add_le_add hb le_rfl

/-- Apply the error operator to both terms of every splitting.
The result is a single integrable majorant for all positive radii. -/
theorem regular_majorant (hs : 0 < s) (x : Whole Plane) (r : ℝ) (hd : 0 < d) :
    wholeCouple.integrand (regularize Plane s x-x) r d ≤ 2^2*wholeCouple.integrand x r d := by
  unfold Couple.integrand
  rw [mul_left_comm ((2:ℝ)^2)]
  apply mul_le_mul_of_nonneg_left _ (weight_nonneg r hd)
  have hp : 0 < (2:ℝ)^2 := by norm_num
  rw [← div_le_iff₀' hp]
  apply wholeCouple.lower
  intro y hy
  obtain ⟨h,hb⟩ := regular_first hs hy
  apply (div_le_iff₀' hp).mpr
  apply (wholeCouple.trial_le _ h _).trans
  refine Couple.cost_le (norm_nonneg _) (wholeFirst.nonneg _) ?_ hb
  have hm := regular_mass hs (x-y)
  rw [map_sub,sub_sub_sub_comm] at hm
  exact hm

/-- At each fixed interpolation scale the zero trial proves
convergence, since the mass error tends to zero. -/
theorem key_limit (x : Whole Plane) (r d : ℝ) :
    Tendsto (fun s => wholeCouple.integrand (regularize Plane s x-x) r d)
      (𝓝[>] 0) (𝓝 0) := by
  have hk : Tendsto (fun s => wholeCouple.key (regularize Plane s x-x) d) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero (fun _ => wholeCouple.nonneg _ _) (g := fun s =>
      ‖regularize Plane s x-x‖^2) ?_ ?_
    · intro s
      simpa [Couple.cost,wholeCouple,wholeFirst] using
        wholeCouple.trial_le (regularize Plane s x-x) (wholeCouple.high.zero_mem) d
    · simpa using (tendsto_iff_norm_sub_tendsto_zero.mp (regularize_limit x)).pow 2
  simpa only [mul_zero,Couple.integrand] using hk.const_mul (Scale.weight r d)

end Upper

end CNSAV.Domain
