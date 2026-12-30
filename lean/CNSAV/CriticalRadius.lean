import CNSAV.CriticalExponent

/-! Choice of the averaging radius using the truncated integral. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace Critical
variable {r p c d a b S D M : ℝ} {μ : Measure Plane}
    {x y : Plane} {E : Type*} [NormedAddCommGroup E] {f : Plane → E} {n : ℕ}

/-- Coefficient of the truncated Lebesgue integral in the radius choice. -/
noncomputable def scale (r c : ℝ) := 2*2^(power r)/c

/-- Positivity for nondegenerate area density. -/
theorem scale_pos (r : ℝ) (hc : 0 < c) : 0 < scale r c := by
  unfold scale
  positivity

/-- If the selected radius fits inside the permitted range, the term
from comparable values is exactly half the lower bound. -/
theorem absorb (hc : 0 < c) (hd : 0 < d) (he : d^2*M=scale r c*S)
    (hb : c*d^2*M ≤ 4*d^2*(d^2*M)^r*D + 2^power r*S) :
    M ≤ (scale r c*S)^r*(8/c*D) := by
  have hl : c*(scale r c*S)=2*2^power r*S := by
    unfold scale
    field_simp
  rw [he] at hb
  apply le_of_mul_le_mul_left _ (show 0 < c*d^2 by positivity)
  rw [show c*d^2*((scale r c*S)^r*(8/c*D)) =
    8*d^2*(scale r c*S)^r*D by field_simp]
  linarith only [hb,show c*d^2*M=2*2^power r*S by rw [mul_assoc,he,hl]]

/-- Choose the radius by the observed critical mass. When it would
exceed one, the ordinary square alone controls the field at the center. -/
theorem optimize (hr : r ∈ Ioo (0:ℝ) 1) (hc : 0 < c) (hs : 0 < S)
    (ha : 0 ≤ a) (hD : 0 ≤ D)
    (h : ∀ d ∈ Ioc (0:ℝ) 1, c*d^2*a^power r ≤
      4*d^2*(d^2*a^power r)^r*D + 2^power r*S) :
    a^power r ≤ (scale r c*S)^r*(a^2+8/c*D) := by
  have hk := scale_pos r hc
  by_cases hu : a^power r ≤ scale r c*S
  · calc
      _ = (a^power r)^r*a^2 := split hr ha
      _ ≤ _ := mul_le_mul (Real.rpow_le_rpow (by positivity) hu hr.1.le)
        (le_add_of_nonneg_right (by positivity)) (sq_nonneg _) (by positivity)
  have hm := lt_of_not_ge hu
  have hp := lt_trans (mul_pos hk hs) hm
  let d := Real.sqrt (scale r c*S/a^power r)
  have hd : 0 < d := Real.sqrt_pos_of_pos (by positivity)
  have he : d^2=scale r c*S/a^power r := Real.sq_sqrt (by positivity)
  have ht : d ≤ 1 := by
    have hw := (div_le_one hp).mpr hm.le
    nlinarith
  exact (absorb hc hd (show d^2*a^power r=scale r c*S by rw [he,div_mul_cancel₀ _ hp.ne'])
    (h d ⟨hd,ht⟩)).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (sq_nonneg _)) (by positivity))

end Critical

end CNSAV.Domain
