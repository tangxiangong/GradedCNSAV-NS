import CNSAV.FrequencyFirst
import CNSAV.MomentComparison

/-! Bounds for the norm of a lifted vector and its complementary intrinsic seminorm. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
open scoped FourierTransform ComplexConjugate
namespace Potential
variable {x y z p t ξ : Plane} {a b c r s d A B C M : ℝ}
    {f g : SchwartzMap Plane ℂ} {φ ψ : Plane → ℝ} {v w : Whole Plane} {j : Fin 2}
variable {F H : Fin 2 → SchwartzMap Plane ℂ} {u : Plane → Plane} {i : Fin 2}

/-- The norm of a graph is controlled by any common upper bound
on squared mass and the homogeneous moment. -/
theorem Represents.bound (hv : Represents v F) (hr : r ∈ Ioo (0:ℝ) 1)
    (hc : 0 ≤ C) (hm : massSq (F 0)+massSq (F 1) ≤ C^2)
    (hj : moment r (F 0)+moment r (F 1) ≤ C^2) :
    (wholeLow r).size v ≤ (1+Real.sqrt (unitFactor r))*C := by
  have hp := (unit_pos hr).le
  change ‖v‖+‖(jump_graph Plane volume r).map v‖ ≤ _
  rw [add_mul,one_mul]
  apply add_le_add
  · exact (sq_le_sq₀ (norm_nonneg _) hc).mp (hv.mass.trans_le hm)
  · apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [(hv.jump hr).2,mul_pow,Real.sq_sqrt hp]
    exact mul_le_mul_of_nonneg_left hj hp

/-- The lift controls both the input mass and its full intrinsic seminorm. -/
theorem lower (hr : r ∈ Ioo (0:ℝ) 1) {ha : r/2 ≤ 1} (hv : Represents v F)
    (hw : Represents w (fun j => times ha (F j))) :
    (wholeLow r).size v ≤ (1+Real.sqrt (unitFactor r))*‖w‖ := by
  have h (i : Fin 2) := comparison ⟨hr.1.le,hr.2.le⟩ ha (F i)
  apply hv.bound hr (norm_nonneg _)
  · rw [hw.mass]
    exact add_le_add (h 0).1 (h 1).1
  · rw [hw.mass]
    exact add_le_add (h 0).2.1 (h 1).2.1

/-- The lift is bounded on the intrinsic graph by the reverse comparison. -/
theorem upper (hr : r ∈ Ioo (0:ℝ) 1) {ha : r/2 ≤ 1} (hv : Represents v F)
    (hw : Represents w (fun j => times ha (F j))) :
    ‖w‖ ≤ Real.sqrt (1+(unitFactor r)⁻¹)*(wholeLow r).size v := by
  have h (i : Fin 2) := (comparison ⟨hr.1.le,hr.2.le⟩ ha (F i)).2.2
  have hp := unit_pos hr
  have hj := (hv.jump hr).2
  have he : moment r (F 0)+moment r (F 1) =
      (unitFactor r)⁻¹*‖(jump_graph Plane volume r).map v‖^2 := by
    rw [hj,inv_mul_cancel_left₀ hp.ne']
  have hm : ‖v‖ ≤ (wholeLow r).size v := le_add_of_nonneg_right (norm_nonneg _)
  have hn : ‖(jump_graph Plane volume r).map v‖ ≤ (wholeLow r).size v :=
    le_add_of_nonneg_left (norm_nonneg _)
  have hs := (wholeLow r).nonneg v
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [hw.mass,mul_pow,Real.sq_sqrt (by positivity),add_mul,one_mul]
  refine (add_le_add (h 0) (h 1)).trans ?_
  rw [add_add_add_comm,← hv.mass,he]
  gcongr

/-- Spending the complementary order of differentiability after the
lift costs only one derivative of the original field. -/
theorem middle_bound (hr : r ∈ Ioo (0:ℝ) 1) {ha : r/2 ≤ 1} (hv : Represents v F)
    (hw : Represents w (fun j => times ha (F j))) (hx : v ∈ wholeFirst.space) :
    (wholeLow (1-r)).size w ≤ (1+Real.sqrt (unitFactor (1-r)))*(2*wholeFirst.size v) := by
  have h (i : Fin 2) := complement hr ha (F i)
  have he : massSq (F 0)+moment 1 (F 0)+(massSq (F 1)+moment 1 (F 1)) ≤
      (2*wholeFirst.size v)^2 := by
    rw [add_add_add_comm,← hv.mass]
    change ‖v‖^2+_ ≤ (2*(‖v‖+‖wholeGradient v‖))^2
    nlinarith only [hv.first hx 0,hv.first hx 1,sq_nonneg ‖v‖,
      mul_nonneg (norm_nonneg v) (norm_nonneg (wholeGradient v))]
  exact hw.bound ⟨sub_pos.mpr hr.2,sub_lt_self _ hr.1⟩
    (mul_nonneg zero_le_two (wholeFirst.nonneg _))
    ((add_le_add (h 0).1 (h 1).1).trans he) ((add_le_add (h 0).2 (h 1).2).trans he)

end Potential

end CNSAV.Domain
