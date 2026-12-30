import CNSAV.CriticalRadius

/-! Algebraic closure of the critical inequality without any prior higher integrability. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace Critical
variable {r p c d a b S D M : ℝ} {μ : Measure Plane}
    {x y : Plane} {E : Type*} [NormedAddCommGroup E] {f : Plane → E} {n : ℕ}

/-- Uniform multiplicative norm bound obtained by absorption. -/
noncomputable def cost (r c : ℝ) := Real.sqrt ((scale r c)^r*(1+8/c))

/-- Remove the power of the tested integral on the right before
passing to the limit in the height cutoff. -/
theorem close (hr : r ∈ Ioo (0:ℝ) 1) (hc : 0 < c) (hs : 0 ≤ S)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : 0 < S → S ≤ (scale r c*S)^r*(a^2+8/c*b^2)) :
    S ≤ (cost r c*(a+b))^power r := by
  have hk := scale_pos r hc
  have hc' : 0 ≤ cost r c := Real.sqrt_nonneg _
  rcases hs.eq_or_lt with he | hp
  · rw [← he]
    positivity
  have hu : S^(1-r) ≤ (cost r c*(a+b))^2 := by
    rw [Real.rpow_sub hp,Real.rpow_one,div_le_iff₀ (by positivity),mul_pow,cost,
      Real.sq_sqrt (by positivity)]
    calc
      _ ≤ _ := h hp
      _ = scale r c^r*S^r*(a^2+8/c*b^2) := by rw [Real.mul_rpow hk.le hs]
      _ ≤ scale r c^r*S^r*((1+8/c)*(a+b)^2) := by
        gcongr
        have he : 0 ≤ 8/c := by positivity
        rw [add_mul,one_mul]
        exact add_le_add (by nlinarith) (mul_le_mul_of_nonneg_left (by nlinarith) he)
      _ = _ := by ring
  have ht : 0 < 1-r := sub_pos.mpr hr.2
  have hm := Real.rpow_le_rpow (by positivity) hu (inv_nonneg.mpr ht.le)
  rw [← Real.rpow_mul hs,mul_inv_cancel₀ ht.ne',Real.rpow_one,← Real.rpow_two,
    ← Real.rpow_mul (by positivity),← div_eq_mul_inv] at hm
  exact hm

end Critical

end CNSAV.Domain
