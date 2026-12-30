import CNSAV.InitialMesh
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! The four exact midpoint children of a physical affine triangle, including the reversed middle child. -/

namespace CNSAV.FEM
open Set Metric MeasureTheory Filter Domain
open scoped Topology RealInnerProductSpace
open Fan
namespace Red

variable {Ω : Polygon} {S E F K : Set Plane} {u v w x y z c p q : Plane}
    {a b d s t : ℝ} {L H : Plane →L[ℝ] ℝ} {T U : Triangle} {i j : Fin 2}
variable {h A : ℝ} {n : ℕ} {m : Triangulation Ω n h A}
    {k l : Option (Fin 3)} {f : Plane → ℝ} {a₀ b₀ : Option Plane}

/-- Index zero is the origin and the two remaining indices are the coordinate vertices. -/
noncomputable def vertex : Fin 3 → Plane := ![0,axis 0,axis 1]

/-- All three listed reference vertices belong to the original generating set. -/
theorem vertex_valid (i : Fin 3) : vertex i ∈ vertices := by
  fin_cases i <;> simp [vertex,vertices,axis]

/-- The enumeration has no repetitions. -/
theorem vertex_inj : Function.Injective vertex := by
  intro i j h
  have hx := congrArg (fun z : Plane => z 0) h
  have hy := congrArg (fun z : Plane => z 1) h
  fin_cases i <;> fin_cases j <;> simp [vertex,axis] at hx hy ⊢

/-- The enumeration exhausts the vertices of the reference simplex. -/
theorem vertex_range : range vertex=vertices := by
  refine Subset.antisymm (range_subset_iff.mpr vertex_valid) ?_
  intro x hx
  change x ∈ ({0,axis 0,axis 1} : Set Plane) at hx
  rcases hx with rfl|rfl|hx
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,(show x=axis 1 from hx).symm⟩

/-- The signed similarity ratio of a child in reference coordinates. -/
noncomputable def ratio : Option (Fin 3) → ℝ
  | none => -(1/2)
  | some _ => 1/2

/-- Translation in reference coordinates for each of the four children. -/
noncomputable def offset : Option (Fin 3) → Plane
  | none => (1/2:ℝ) • (axis 0+axis 1)
  | some i => (1/2:ℝ) • vertex i

/-- All four similarity factors have absolute value one half. -/
theorem abs_ratio (k : Option (Fin 3)) : |ratio k|=1/2 := by
  cases k <;> norm_num [ratio]

/-- The signed ratio is invertible. -/
theorem ratio_ne (k : Option (Fin 3)) : ratio k ≠ 0 :=
  abs_pos.mp (by rw [abs_ratio]; norm_num)

/-- The corners and middle child are concrete affine triangles in the same plane. -/
noncomputable def child (T : Triangle) (k : Option (Fin 3)) : Triangle :=
  ⟨(LinearEquiv.smulOfNeZero ℝ Plane (ratio k) (ratio_ne k)).toContinuousLinearEquiv.trans
    T.frame,T.map (offset k)⟩

/-- Linear part of the affine child. -/
theorem frame (T : Triangle) (k : Option (Fin 3)) (z : Plane) :
    (child T k).frame z=ratio k • T.frame z := map_smul T.frame (ratio k) z

/-- Map from the child reference simplex through the parent. -/
theorem at_parent (T : Triangle) (k : Option (Fin 3)) (z : Plane) :
    (child T k).map z=T.map (ratio k • z+offset k) := by
  rw [Triangle.map,frame,Triangle.map,map_add,map_smul,add_assoc]
  rfl

/-- Map expressed as an ambient homothety of the parent. -/
theorem homothety (T : Triangle) (k : Option (Fin 3)) (z : Plane) :
    (child T k).map z=ratio k • T.map z+(T.map (offset k)-ratio k • T.origin) := by
  rw [at_parent,Triangle.map,map_add,map_smul,Triangle.map,smul_add,Triangle.map]
  abel

end Red

end CNSAV.FEM
