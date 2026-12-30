import CNSAV.TestLipschitz
import CNSAV.PolynomialHessian

/-! Derive the nodal W¹,∞ stability estimate from the two physical edge increments. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {n k : ℕ} {h A κ C : ℝ} {mesh : Triangulation Ω n h A}
variable {f p : Plane → Plane} {M : ℝ} {T : Triangle}

/-- An affine scalar equals the value at the origin plus its
constant linear part. The derivative acts exactly on differences. -/
theorem affine_difference {φ : Plane → ℝ} (hφ : FEM.Polynomial 1 φ) (x y z : Plane) :
    fderiv ℝ φ x (y-z)=φ y-φ z := by
  have hh := hφ.coefficients
  rw [pow_one] at hh
  obtain ⟨⟨c,L⟩,rfl⟩ := hh
  change fderiv ℝ (fun x => c+L.toContinuousLinearMap x) _ _=c+L y-(c+L z)
  rw [fderiv_const_add,ContinuousLinearMap.fderiv,map_sub]
  simp

/-- The two edge increments of the interpolant are its physical
directional derivatives along the columns of the affine frame. -/
theorem affine_edge (hp : PolyField 1 p) (T : Triangle) (j : Fin 2) (x : Plane) :
    fderiv ℝ p x (T.frame (axis j))=p (T.map (axis j))-p (T.map 0) := by
  have h : T.frame (axis j)=T.map (axis j)-T.map 0 := by simp [Triangle.map]
  ext i
  rw [h,← component_derivative hp.smooth,affine_difference (hp i)]
  rfl

/-- Bounding a plane linear map on the two coordinate axes controls
it in every direction. -/
theorem two_axes_bound (L : Plane →L[ℝ] Plane)
    (he : ∀ j, ‖L (axis j)‖ ≤ M) (x : Plane) : ‖L x‖ ≤ 2*M*‖x‖ := by
  have h (j) : ‖x j • L (axis j)‖ ≤ ‖x‖*M := by
    rw [norm_smul]
    exact mul_le_mul (PiLp.norm_apply_le x j) (he j) (norm_nonneg _) (norm_nonneg _)
  nth_rw 1 [← axis_expansion x]
  rw [map_add,map_smul,map_smul]
  exact (norm_add_le _ _).trans (by linarith only [h 0,h 1])

/-- A physical affine interpolant of Lipschitz values at the
vertices has a bounded gradient, with no mesh-size term left. -/
theorem nodal_bound (shape : T.Shape h κ) (hp : PolyField 1 p)
    (he : ∀ x ∈ vertices, p (T.map x)=f (T.map x))
    (hm : 0 ≤ M) (hl : ∀ x y, ‖f x-f y‖ ≤ M*‖x-y‖) (x : Plane) :
    ‖jacobian p x‖ ≤ 4*κ^2*M := by
  have hh := shape.pos
  have hk := zero_lt_one.trans_le shape.one
  let L := (fderiv ℝ p x).comp T.frame.toContinuousLinearMap
  have hb (j : Fin 2) : ‖L (axis j)‖ ≤ M*(κ*h) := by
    change ‖fderiv ℝ p x (T.frame (axis j))‖ ≤ _
    have hv : axis j ∈ vertices := by fin_cases j <;> simp [vertices,axis]
    rw [affine_edge hp,he _ hv,he _ (by simp [vertices])]
    apply (hl _ _).trans
    exact mul_le_mul_of_nonneg_left
      ((shape.upper _ _).trans (by simp [axis])) hm
  have ha : ‖fderiv ℝ p x‖ ≤ 2*κ^2*M := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro z
    have hd := two_axes_bound L hb (T.frame.symm z)
    have hi := (T.frame.symm.toContinuousLinearMap.le_opNorm z).trans
      (mul_le_mul_of_nonneg_right shape.inverse_frame (norm_nonneg _))
    change ‖fderiv ℝ p x (T.frame (T.frame.symm z))‖ ≤ _ at hd
    rw [T.frame.apply_symm_apply] at hd
    apply (hd.trans (mul_le_mul_of_nonneg_left hi (by positivity))).trans_eq
    field_simp
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  exact (jacobian_bound p x).trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) ha 2) (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring))

end CNSAV.Domain
