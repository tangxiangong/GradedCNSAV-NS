import CNSAV.ReferenceGeometry
import CNSAV.PlaneDeterminant

/-! Frame and determinant bounds from the physical cell diameter, without an angle or aspect-ratio assumption. -/

namespace CNSAV.FEM
open Set Metric MeasureTheory Filter Domain
open scoped Topology RealInnerProductSpace
variable {Ω : Polygon} {T : Triangle} {n : ℕ} {h A κ r s : ℝ} {x y z : Plane}


/-- The two columns of the affine map are actual edge vectors, so
their lengths are bounded by any upper bound on the diameter. -/
theorem column_length (hd : diam T.cell ≤ h) (i : Fin 2) : ‖T.frame (axis i)‖ ≤ h := by
  have ha : axis i ∈ reference := by
    fin_cases i <;> simp [reference_iff,axis]
  have hb : (0:Plane) ∈ reference := by simp [reference_iff]
  have he := (dist_le_diam_of_mem T.compact.isBounded
    (mem_image_of_mem T.map ha) (mem_image_of_mem T.map hb)).trans hd
  simpa only [dist_eq_norm,Triangle.map,map_zero,add_sub_add_right_eq_sub,sub_zero] using he

/-- The physical diameter controls the Euclidean operator norm
uniformly in the frame and vertex ordering. -/
theorem frame_upper (hd : diam T.cell ≤ h) (x : Plane) :
    ‖T.frame x‖ ≤ 2*h*‖x‖ := by
  have he (i : Fin 2) : ‖x i • T.frame (axis i)‖ ≤ h*‖x‖ := by
    rw [norm_smul,mul_comm]
    exact mul_le_mul (column_length hd i) (PiLp.norm_apply_le _ _)
      (norm_nonneg _) (diam_nonneg.trans hd)
  nth_rw 1 [← axis_expansion x]
  rw [map_add,map_smul,map_smul,two_mul,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (he 0) (he 1))

/-- No separate area upper hypothesis is needed in the physical
shape convention. Both products in the determinant cost at most h². -/
theorem jac_upper (hd : diam T.cell ≤ h) : T.jac ≤ 2*h^2 := by
  have hb (i j : Fin 2) : |T.frame (axis i) j| ≤ h :=
    (PiLp.norm_apply_le _ j).trans (column_length hd i)
  have hp := diam_nonneg.trans hd
  rw [Triangle.jac,plane_det,two_mul,sq]
  simp only [ContinuousLinearEquiv.coe_coe]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul (hb 0 0) (hb 1 1) (abs_nonneg _) hp)
    (mul_le_mul (hb 1 0) (hb 0 1) (abs_nonneg _) hp)

end CNSAV.FEM
