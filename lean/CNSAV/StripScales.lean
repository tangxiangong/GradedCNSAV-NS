import CNSAV.SegmentIntegral
import CNSAV.JumpBounds

/-! Uniform choices for the boundary-strip proof of subcritical extension by zero. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace BoundaryStrip
variable {B : Radii Ω} {r t d s K : ℝ} {N i j : ℕ}
    {x y z : Plane}

/-- An integer number of interior comparisons and the common
ratio of successive lengths. Growth with the integer is linear,
so the final requirement is feasible precisely below one half. -/
structure Parameters (B : Radii Ω) (r K : ℝ) (N : ℕ) : Prop where
  /-- At least one comparison point. -/
  count : 1 ≤ (N:ℝ)
  /-- All compositions used to compare strips have Jacobian bounded below. -/
  large : 2*((N:ℝ)+1) ≤ K
  /-- A single annulus accommodates all the comparison points. -/
  width : B.a+((N:ℝ)+1)*(B.b+B.a) ≤ B.a*K
  /-- The coefficient of the preceding, larger strip can be absorbed. -/
  small : 16*K^(2*r) ≤ (N:ℝ)

/-- The scale ratio is strictly larger than one. -/
theorem Parameters.one (h : Parameters B r K N) : 1 < K := by
  linarith only [h.count,h.large]

/-- The choice of comparison radii depends only on the two polygon
radii and the subcritical order. -/
theorem parameters (B : Radii Ω) (hr : r ∈ Ioo (0:ℝ) (1/2)) :
    ∃ K N, Parameters B r K N := by
  let L := 4*(1+B.b/B.a)
  have ha := B.pos
  have hb := B.outer
  have hl : 4 ≤ L := by unfold L; linarith [show 0 ≤ B.b/B.a by positivity]
  have hl₀ : 0 < L := by linarith
  have he : 0 < 1-2*r := by linarith [hr.2]
  obtain ⟨N,hN⟩ := exists_nat_gt (max 1 ((16*L^(2*r))^((1-2*r)⁻¹)))
  obtain ⟨hn,h⟩ := max_lt_iff.mp hN
  have hn₀ : 0 < (N:ℝ) := by linarith
  refine ⟨L*N,N,hn.le,?_,?_,?_⟩
  · nlinarith only [hn,mul_le_mul_of_nonneg_right hl hn₀.le]
  · rw [← mul_assoc,show B.a*L=4*(B.a+B.b) by unfold L; field_simp]
    nlinarith only [ha,hb,mul_le_mul_of_nonneg_left hn.le (add_nonneg ha.le hb.le)]
  · have hc := Real.rpow_le_rpow (by positivity) h.le he.le
    rw [← Real.rpow_mul (by positivity),inv_mul_cancel₀ he.ne',Real.rpow_one] at hc
    rw [Real.mul_rpow hl₀.le hn₀.le,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by
      rw [← Real.rpow_add hn₀,sub_add_cancel,Real.rpow_one])

/-- A relative boundary strip, with physical width a t. -/
def strip (B : Radii Ω) (t : ℝ) : Set Plane :=
  Ω.region ∩ ⋃ z ∈ Ω.regionᶜ, ball z (B.a*t)

/-- Each boundary strip is open and hence measurable. -/
theorem open_strip (B : Radii Ω) (t : ℝ) : IsOpen (strip B t) :=
  Ω.isOpen.inter (isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball)

/-- Membership is equivalent to an exterior witness at a strictly
smaller distance than the strip width. -/
theorem in_strip : x ∈ strip B t ↔ x ∈ Ω.region ∧
    ∃ w ∉ Ω.region, dist x w < B.a*t := by
  simp [strip,mem_ball]

end BoundaryStrip

end CNSAV.Domain
