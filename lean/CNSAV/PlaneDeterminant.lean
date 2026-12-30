import CNSAV.Directional

/-! The plane determinant, including its sign in normal-trace changes of variables. -/

namespace CNSAV.FEM
open Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology
variable {i j m n : ℕ} {x y a b : ℝ} {φ ψ : Plane → ℝ} {T : Triangle}
open Domain
variable {u v w : Plane} {f : Plane → Plane} {l : Fin 3}

/-- Plane determinant in the orthonormal Cartesian basis. -/
theorem plane_det (L : Plane →L[ℝ] Plane) :
    L.det=L (axis 0) 0*L (axis 1) 1-L (axis 1) 0*L (axis 0) 1 := by
  let B := EuclideanSpace.basisFun (Fin 2) ℝ
  change LinearMap.det L.toLinearMap=_
  rw [← LinearMap.det_toMatrix B.toBasis,Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply,B,EuclideanSpace.basisFun_apply,
    EuclideanSpace.basisFun_repr]
  rfl

/-- The alternating area pairing in physical Cartesian coordinates. -/
noncomputable def signedArea (u v : Plane) := u 0*v 1-u 1*v 0

/-- Transformation of a signed area by a linear map of the plane. -/
theorem signedArea_map (L : Plane →L[ℝ] Plane) (u v : Plane) :
    signedArea (L u) (L v)=L.det*signedArea u v := by
  have h (w : Plane) : L w=w 0 • L (axis 0)+w 1 • L (axis 1) := by
    rw [← map_smul,← map_smul,← map_add,axis_expansion]
  rw [h u,h v,plane_det]
  simp only [signedArea,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  ring

end CNSAV.FEM
