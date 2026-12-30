import CNSAV.CellMeasure

/-! A two-dimensional lower area bound from the lower singular value. -/

namespace CNSAV.FEM
open Set MeasureTheory Filter Metric
open scoped ContDiff ENNReal Topology RealInnerProductSpace

variable {Ω : Polygon} {n k : ℕ} {h A : ℝ} {mesh : Triangulation Ω n h A}
    {T : Triangle}

/-- A coordinate proof of the determinant bound for a plane map.
The factor two avoids requiring a sharp matrix inequality. -/
theorem det_bound (L : Plane →L[ℝ] Plane) : |L.det| ≤ 2*‖L‖^2 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have h (i j : Fin 2) : |LinearMap.toMatrix b.toBasis b.toBasis L.toLinearMap i j| ≤ ‖L‖ := by
    rw [LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis,OrthonormalBasis.coe_toBasis_repr_apply]
    change |b.repr (L (b j)) i| ≤ _
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ _).trans ((b.repr.norm_map _).le.trans
      ((L.le_opNorm _).trans (by rw [b.norm_eq_one,mul_one])))
  change |LinearMap.det L.toLinearMap| ≤ _
  rw [← LinearMap.det_toMatrix b.toBasis,Matrix.det_fin_two]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,two_mul,sq]
  exact add_le_add (mul_le_mul (h 0 0) (h 1 1) (abs_nonneg _) (norm_nonneg _))
    (mul_le_mul (h 0 1) (h 1 0) (abs_nonneg _) (norm_nonneg _))

/-- Inverse affine change of variables costs at most A/h. -/
theorem Triangle.Shape.inverse_frame (s : T.Shape h A) :
    ‖T.frame.symm.toContinuousLinearMap‖ ≤ A/h := by
  have hp := s.pos
  have ha := zero_lt_one.trans_le s.one
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  have hx := s.lower (T.frame.symm x) 0
  simp only [map,map_zero,add_sub_add_right_eq_sub,T.frame.apply_symm_apply,sub_zero] at hx
  change ‖T.frame.symm x‖ ≤ _
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  rw [div_mul_eq_mul_div,div_le_iff₀ ha] at hx
  linarith only [hx]

/-- The lower bound supplies the missing direction of the area
scaling in the mass-to-supremum estimate. -/
theorem Triangle.Shape.area_lower (s : T.Shape h A) :
    h^2 ≤ 2*A^2*T.jac := by
  have hp := s.pos
  have hj := T.jac_pos
  have h₁ := (det_bound T.frame.symm.toContinuousLinearMap).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) s.inverse_frame 2) zero_le_two)
  change |LinearMap.det T.frame.toLinearEquiv.symm.toLinearMap| ≤ _ at h₁
  rw [LinearEquiv.det_coe_symm,abs_inv] at h₁
  change T.jac⁻¹ ≤ _ at h₁
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity),inv_mul_le_iff₀ hj] at h₁
  linarith only [h₁]

end CNSAV.FEM
