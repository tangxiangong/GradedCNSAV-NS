import CNSAV.PlaneDeterminant
import CNSAV.RTMoments
import CNSAV.ReferenceGeometry

/-! Reference sides, their images, and outward length-weighted normals in both physical orientations. -/

namespace CNSAV.FEM
open Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology
variable {i j m n : ℕ} {x y a b : ℝ} {φ ψ : Plane → ℝ} {T : Triangle}
open Domain
variable {u v w : Plane} {f : Plane → Plane} {l : Fin 3}

/-- Affine parametrization of a reference side in positive orientation. -/
noncomputable def refSide (j : Fin 3) (t : ℝ) :=
  (side j).1+t • ((side j).2-(side j).1)

/-- Coordinate formula for each of the three oriented sides. -/
theorem refSide_eq (t : ℝ) :
    refSide 0 t= !₂[t,0] ∧ refSide 1 t= !₂[1-t,t] ∧ refSide 2 t= !₂[0,1-t] := by
  refine ⟨?_,?_,?_⟩ <;> ext i <;> fin_cases i <;> simp [refSide,side,axis,sub_eq_add_neg]

/-- A physical edge is the image of the corresponding reference vector. -/
theorem Triangle.edge_eq (T : Triangle) (j : Fin 3) :
    T.edge j=T.frame ((side j).2-(side j).1) := by
  rw [edge,map,map,map_sub,add_sub_add_right_eq_sub]

/-- The physical parametrization includes the affine translation. -/
theorem Triangle.point_eq (T : Triangle) (j : Fin 3) (t : ℝ) :
    T.point j t=T.map (refSide j t) := by
  unfold point refSide
  rw [T.edge_eq,map,map,map_add,map_smul,add_right_comm]

/-- Every edge point, endpoints included, belongs to the closed cell. -/
theorem Triangle.point_mem (T : Triangle) (j : Fin 3) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    T.point j t ∈ T.cell := by
  rw [T.point_eq]
  refine ⟨_,(reference_iff _).mpr ?_,rfl⟩
  obtain ⟨h₁,h₂,h₃⟩ := refSide_eq t
  fin_cases j <;> simp [h₁,h₂,h₃] <;> constructor <;> linarith only [ht.1,ht.2]

/-- Continuity for integration on the closed edge. -/
theorem Triangle.point_continuous (T : Triangle) (j : Fin 3) : Continuous (T.point j) :=
  continuous_const.add (continuous_id.smul continuous_const)

/-- Formula for the flux of a constant vector. The sign of the
determinant is absorbed in the outward-normal convention. -/
theorem Triangle.normal_dot (T : Triangle) (w : Plane) (j : Fin 3) :
    ⟪w,T.normal j⟫=T.jac*signedArea (T.frame.symm w) ((side j).2-(side j).1) := by
  have hp (i : Fin 2) : ⟪w,axis i⟫=w i := by
    simp [axis,PiLp.inner_apply]
  have h := signedArea_map T.frame.toContinuousLinearMap
    (T.frame.symm w) ((side j).2-(side j).1)
  rw [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply,← T.edge_eq] at h
  rw [normal,real_inner_smul_right,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
    hp,hp,mul_comm (T.edge j 1),mul_comm (T.edge j 0)]
  change _*signedArea w (T.edge j)=_
  rw [h,jac]
  split
  · next he => rw [abs_of_neg he]; ring
  · next he => rw [abs_of_nonneg (not_lt.mp he),one_mul]

end CNSAV.FEM
