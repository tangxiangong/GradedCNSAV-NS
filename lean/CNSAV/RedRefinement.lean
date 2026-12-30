import CNSAV.VertexValues
import CNSAV.RedCover
import CNSAV.RedDistinct
import CNSAV.RedOpen
import CNSAV.RedFace
import CNSAV.RedScaling

/-! Assembly of a conforming midpoint subdivision with exact diameter and unchanged uniform shape bound. -/

namespace CNSAV.FEM
open Set Metric MeasureTheory Filter Domain
open scoped Topology RealInnerProductSpace
open Fan
namespace Red

variable {Ω : Polygon} {S E F K : Set Plane} {u v w x y z c p q : Plane}
    {a b d s t : ℝ} {L H : Plane →L[ℝ] ℝ} {T U : Triangle} {i j : Fin 2}
variable {h A : ℝ} {n : ℕ} {m : Triangulation Ω n h A}
    {k l : Option (Fin 3)} {f : Plane → ℝ} {a₀ b₀ : Option Plane}

/-- Interior disjointness follows from the old cells for different
parents and from the proper common face for distinct siblings. -/
theorem separate (m : Triangulation Ω n h A) {i j : Fin n} (ne : (i,k) ≠ (j,l)) :
    Disjoint (interior (child (m.elem i) k).cell) (interior (child (m.elem j) l).cell) := by
  by_cases h : i=j
  · subst j
    exact disjoint_of_face (face m i i k l)
      ((nodes_inj _).ne (fun e => ne (by rw [e])))
  exact (m.disjoint h).mono (interior_mono (inside _ _)) (interior_mono (inside _ _))

/-- Subdivide all elements by edge midpoints. The resulting finite
mesh has the same uniform coefficient and exactly half the mesh size. -/
theorem refine (m : Triangulation Ω n h A) (hv : ∀ i, InteriorVertex Ω (m.elem i)) :
    ∃ (N : ℕ) (p : Triangulation Ω N (h/2) A), ∀ i, InteriorVertex Ω (p.elem i) := by
  let P := Fin n × Option (Fin 3)
  let N := Fintype.card P
  let g : Fin N ≃ P := (Fintype.equivFin P).symm
  let T := fun i => child (m.elem (g i).1) (g i).2
  have union : (⋃ i, (T i).cell)=closure Ω.region := by
    refine Subset.antisymm (iUnion_subset fun i => (inside _ _).trans (m.cell_subset _)) ?_
    intro x hx
    rw [← m.cover] at hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨k,hk⟩ := covers hi
    obtain ⟨j,hj⟩ := g.surjective (i,k)
    exact mem_iUnion.mpr ⟨j,by simpa [T,hj] using hk⟩
  have big : ∃ i, diam (T i).cell=h/2 := by
    obtain ⟨i,hi⟩ := m.largest
    obtain ⟨j,hj⟩ := g.surjective (i,none)
    exact ⟨j,by simp [T,hj,diameter,hi]⟩
  let p : Triangulation Ω N (h/2) A :=
    ⟨T,union,fun i j e => separate m (g.injective.ne e),fun i j _ => face m _ _ _ _,
      fun i => (diameter _ _).trans_le (div_le_div_of_nonneg_right (m.diameter _) (by norm_num)),
      big,fun i => uniform (m.shape _) _⟩
  exact ⟨N,p,fun i => open_node (m.cell_subset _) (hv _) _⟩

end Red

end CNSAV.FEM
