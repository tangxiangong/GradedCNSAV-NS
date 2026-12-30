import CNSAV.PolygonInfinity
import CNSAV.PolygonInterpolation
import CNSAV.EndpointBudget

/-! # Unrestricted second-order endpoint on a polygon

The full second-order space uses two weak derivatives. Comparing the
zero and identity trials in the ordinary interpolation couple gives the
inclusion into every intermediate space of order `1+r`. This also verifies
boundedness at the integer endpoint without using the fractional difference
quotient at order one.
-/

namespace CNSAV.Domain
open FEM Spatial Scale Set

/-- For every intermediate exponent `0 < r < 1`, the full polygonal
second-order norm controls the norm of order `1+r`. The comparison has
a field-independent positive constant and imposes no trace condition. -/
theorem polygon_second_to_high (Ω : Polygon) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ u ∈ fullSecond Ω,
      u ∈ (sobolev Ω r).high.space ∧ (sobolev Ω r).high.size u ≤ C*strongNorm u := by
  obtain ⟨A,ha,hi⟩ := ordinary_interpolation Ω r hr
  have ha' := zero_lt_one.trans_le ha
  have hn := normal_pos hr
  refine ⟨A*Real.sqrt (2*normal r),by positivity,?_⟩
  intro u hu
  by_cases hz : u = 0
  · subst u
    refine ⟨(sobolev Ω r).high.space.zero_mem,?_⟩
    rw [(sobolev Ω r).high.zero]
    exact mul_nonneg (by positivity) ((norm_nonneg _).trans (strong_lower _))
  have hp := (norm_pos_iff.mpr hz).trans_le (strong_lower u)
  have hm : firstNorm u ≤ strongNorm u :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans (le_add_of_nonneg_right (norm_nonneg _))
  have h₀ (d : ℝ) : (ordinaryCouple Ω).key u d ≤ strongNorm u^2 := by
    refine le_trans ?_ (pow_le_pow_left₀ ((firstClass Ω).nonneg u) hm 2)
    simpa [Couple.cost,ordinaryCouple,strongNorm,firstNorm,firstClass] using
      (ordinaryCouple Ω).trial_le u (fullSecond Ω).zero_mem d
  have h₁ (d : ℝ) : (ordinaryCouple Ω).key u d ≤ d^2*strongNorm u^2 := by
    simpa [Couple.cost,ordinaryCouple,firstNorm] using (ordinaryCouple Ω).trial_le u hu d
  have h := Couple.endpoint hr hp hp h₀ h₁
  rw [mul_assoc,← Real.rpow_add hp,sub_add_cancel,Real.rpow_one] at h
  rw [mul_assoc]
  exact hi.higher u hu.1 _ (by positivity) h

/-- At the integer endpoint, full second-order fields on the polygon
are essentially bounded with a constant depending only on the polygon. -/
theorem polygon_second_embedding (Ω : Polygon) :
    ∃ C : ℝ, 0 < C ∧ ∀ u ∈ fullSecond Ω,
      u ∈ bounded Ω ∧ normAt 0 u ≤ C*strongNorm u := by
  have hr : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  obtain ⟨A,ha,h⟩ := polygon_second_to_high Ω hr
  obtain ⟨C,hc,h'⟩ := polygon_high_embedding Ω hr
  refine ⟨C*A,mul_pos hc ha,?_⟩
  intro u hu
  obtain ⟨hv,hv'⟩ := h u hu
  obtain ⟨hb,hb'⟩ := h' u hv
  rw [mul_assoc]
  exact ⟨hb,hb'.trans (mul_le_mul_of_nonneg_left hv' hc.le)⟩

end CNSAV.Domain
