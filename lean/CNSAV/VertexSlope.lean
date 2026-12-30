import CNSAV.VertexLoss
import CNSAV.NodalBound
import CNSAV.TaylorSegment

/-! Recover the physical gradient error from the three Taylor remainders. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {n : ℕ} {h A κ C : ℝ} {mesh : Triangulation Ω n h A}
    {T : Triangle} {E : Type*} [NormedAddCommGroup E]
    {d : Plane → E} {q : Plane → Plane → E} {x y : Plane}
namespace Vertex
variable {f p : Plane → Plane} {g : Plane → Tensor} {M : ℝ}
    {u v : Velocity Ω} {w : MatrixField Ω} {i : Fin n}

/-- Unflattening a matrix is contractive from Frobenius to operator norm. -/
theorem action_bound : ‖action.flip‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun G => ?_
  rw [one_mul]
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z =>
    (multiply_bound z G).trans_eq (mul_comm _ _)

/-- Conversely the two coordinate axes control all four entries. -/
theorem matrix_bound (G : Tensor) : ‖G‖^2 ≤ 4*‖action.flip G‖^2 := by
  have h (i j : Fin 2) : ‖G (i,j)‖ ≤ ‖action.flip G‖ := by
    have he : G (i,j)=action.flip G (axis j) i := by
      change _=multiply (axis j) G i
      fin_cases j <;> simp [axis]
    rw [he]
    exact (PiLp.norm_apply_le _ _).trans (((action.flip G).le_opNorm _).trans
      (by simp [axis]))
  rw [EuclideanSpace.norm_sq_eq]
  apply (Finset.sum_le_sum (g := fun _ => ‖action.flip G‖^2)
    (fun ⟨i,j⟩ _ => pow_le_pow_left₀ (norm_nonneg _) (h i j) 2)).trans
  simp

/-- Shape scaling converts a bound for both physical edge increments
to the Frobenius norm, at the cost of one inverse mesh power. -/
theorem physical_bound (shape : T.Shape h κ) (G : Tensor) (hm : 0 ≤ M)
    (he : ∀ j, ‖action.flip G (T.frame (axis j))‖ ≤ M) :
    ‖G‖^2 ≤ 4*(2*M*(κ/h))^2 := by
  have hh := shape.pos
  have hk := zero_lt_one.trans_le shape.one
  apply (matrix_bound G).trans
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (by norm_num)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  have ha := two_axes_bound ((action.flip G).comp T.frame.toContinuousLinearMap)
    he (T.frame.symm z)
  have hi := (T.frame.symm.toContinuousLinearMap.le_opNorm z).trans
    (mul_le_mul_of_nonneg_right shape.inverse_frame (norm_nonneg _))
  change ‖action.flip G (T.frame (T.frame.symm z))‖ ≤ _ at ha
  rw [T.frame.apply_symm_apply] at ha
  exact (ha.trans (mul_le_mul_of_nonneg_left hi (by positivity))).trans_eq
    (mul_assoc _ _ _).symm

/-- Error of the affine prediction from x to the physical vertex y. -/
noncomputable def defect (f : Plane → Plane) (g : Plane → Tensor) (x y : Plane) :=
  Taylor.remainder f (fun z => action.flip (g z)) y x

/-- The error in an edge increment is exactly the difference of
the two remainders, with the same base point x in both expansions. -/
theorem edge_error (T : Triangle) (f : Plane → Plane) (g : Plane → Tensor)
    (x : Plane) (j : Fin 2) :
    action.flip (jacobian (T.interpolate f) x-g x) (T.frame (axis j))=
      defect f g x (T.map (axis j))-defect f g x (T.map 0) := by
  have hv : axis j ∈ vertices := by fin_cases j <;> simp [vertices,axis]
  have h₀ : (0:Plane) ∈ vertices := by simp [vertices]
  have he : T.frame (axis j)=T.map (axis j)-T.map 0 := by simp [Triangle.map]
  rw [map_sub,ContinuousLinearMap.sub_apply]
  change multiply _ (jacobian _ _)-_=_
  rw [jacobian_action,affine_edge (T.interpolate_field f),
    T.interpolate_vertex f hv,T.interpolate_vertex f h₀,he]
  simp only [defect,Taylor.remainder,map_sub]
  abel

/-- Pointwise squared gradient estimate, expressed through the
three squared Taylor errors evaluated at a common base point. -/
theorem slope (shape : T.Shape h κ) (f : Plane → Plane) (g : Plane → Tensor) (x : Plane) :
    ‖jacobian (T.interpolate f) x-g x‖^2 ≤
      (64*(κ/h)^2)*loss T (defect f g x) := by
  let M := Real.sqrt (loss T (defect f g x))
  have hm : 0 ≤ M := Real.sqrt_nonneg _
  refine (physical_bound shape _ (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hm) ?_).trans_eq ?_
  · intro j
    rw [edge_error,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add
      (value T _ (show axis j ∈ vertices by fin_cases j <;> simp [vertices,axis]))
      (value T _ (by simp [vertices])))
  · rw [show 4*(2*(2*M)*(κ/h))^2=64*(κ/h)^2*M^2 by ring,
      show M^2=_ from Real.sq_sqrt (loss_nonneg _ _)]

end Vertex

end CNSAV.Domain
