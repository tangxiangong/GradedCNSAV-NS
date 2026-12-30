import CNSAV.CellMeasure
import CNSAV.PartialDerivative
import Mathlib.Analysis.Convex.Combination

/-! Coordinate description of the closed and open reference element and its affine images. -/

namespace CNSAV.FEM
open Set Metric MeasureTheory Filter
open scoped RealInnerProductSpace Topology ContDiff ENNReal
variable {T : Triangle} {x y : Plane} {r s : ℝ}

/-- The barycentric inequalities for the closed unit triangle. -/
theorem reference_iff (x : Plane) :
    x ∈ reference ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0+x 1 ≤ 1 := by
  constructor
  · let S := {y : Plane | 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 0+y 1 ≤ 1}
    have h : Convex ℝ S := by
      rintro z ⟨h₁,h₂,h₃⟩ y ⟨h₄,h₅,h₆⟩ a b ha hb he
      simp only [S,mem_setOf_eq,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
      exact ⟨by positivity,by positivity,by
        linarith only [he,mul_le_mul_of_nonneg_left h₃ ha,mul_le_mul_of_nonneg_left h₆ hb]⟩
    have hv : vertices ⊆ S := by
      simp [vertices,S,insert_subset_iff]
    exact fun hx => convexHull_min hv h hx
  · rintro ⟨h₁,h₂,h₃⟩
    apply mem_convexHull_of_exists_fintype ![1-(x 0+x 1),x 0,x 1] ![(0 : Plane),axis 0,axis 1]
    · intro i
      fin_cases i <;> simp [h₁,h₂,sub_nonneg.mpr h₃]
    · simp [Fin.sum_univ_succ]
    · intro i
      fin_cases i <;> simp [vertices,axis]
    · ext i
      fin_cases i <;> simp [Fin.sum_univ_succ,axis]

private theorem reference_shift (hx : x ∈ interior reference) :
    ∃ a : ℝ, 0 < a ∧ ∀ i, x-a • axis i ∈ reference ∧ x+a • axis i ∈ reference := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  refine ⟨r/2,half_pos hr,fun i => ⟨h ?_,h ?_⟩⟩ <;>
    simp [mem_ball,dist_eq_norm,norm_smul,axis,EuclideanSpace.norm_single,
      Real.norm_of_nonneg (half_pos hr).le,half_lt_self hr]

/-- Strict barycentric inequalities describe exactly the open cell. -/
theorem reference_open (x : Plane) :
    x ∈ interior reference ↔ 0 < x 0 ∧ 0 < x 1 ∧ x 0+x 1 < 1 := by
  constructor
  · intro hx
    obtain ⟨a,ha,h⟩ := reference_shift hx
    have h₁ := ((reference_iff _).mp (h 0).1).1
    have h₂ := ((reference_iff _).mp (h 1).1).2.1
    have h₃ := ((reference_iff _).mp (h 0).2).2.2
    simp [axis] at h₁ h₂ h₃
    exact ⟨by linarith,by linarith,by linarith⟩
  · let S := {y : Plane | 0 < y 0 ∧ 0 < y 1 ∧ y 0+y 1 < 1}
    have hc (i : Fin 2) : Continuous (fun x : Plane => x i) := (EuclideanSpace.proj i).continuous
    have hs : IsOpen S :=
      (isOpen_lt continuous_const (hc 0)).inter
        ((isOpen_lt continuous_const (hc 1)).inter (isOpen_lt ((hc 0).add (hc 1)) continuous_const))
    exact fun hx => interior_maximal (fun y hy => (reference_iff y).mpr
      ⟨hy.1.le,hy.2.1.le,hy.2.2.le⟩) hs hx

/-- Nonempty interior for every invertible affine element. -/
theorem Triangle.open_nonempty (T : Triangle) : (interior T.cell).Nonempty := by
  refine ⟨T.map !₂[1/4,1/4],(T.map_inside _).mpr ((reference_open _).mpr ?_)⟩
  norm_num

end CNSAV.FEM
