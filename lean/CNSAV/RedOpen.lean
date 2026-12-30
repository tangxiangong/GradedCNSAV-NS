import CNSAV.RedSamples

/-! Inheritance of an interior vertex on each triangle throughout the conforming refinements. -/

namespace CNSAV.FEM
open Set Metric MeasureTheory Filter Domain
open scoped Topology RealInnerProductSpace
open Fan
namespace Red

variable {Ω : Polygon} {S E F K : Set Plane} {u v w x y z c p q : Plane}
    {a b d s t : ℝ} {L H : Plane →L[ℝ] ℝ} {T U : Triangle} {i j : Fin 2}
variable {h A : ℝ} {n : ℕ} {m : Triangulation Ω n h A}
    {k l : Option (Fin 3)} {f : Plane → ℝ} {a₀ b₀ : Option Plane}

/-- Given a specified old vertex, a distinct second vertex exists. -/
theorem other_vertex (hx : x ∈ T.map '' vertices) :
    ∃ y ∈ T.map '' vertices, y ≠ x := by
  obtain ⟨w,hw,rfl⟩ := hx
  obtain ⟨i,rfl⟩ := (show w ∈ range vertex by rwa [vertex_range])
  obtain ⟨j,hj,_⟩ := third i i
  exact ⟨_,⟨_,vertex_valid j,rfl⟩,(corner_inj T).ne hj⟩

/-- Every child has a vertex that uses the old interior vertex with
weight one half, including the case of a repeated endpoint. -/
theorem open_node (hc : T.cell ⊆ closure Ω.region) (ht : InteriorVertex Ω T)
    (k : Option (Fin 3)) : InteriorVertex Ω (child T k) := by
  obtain ⟨x,hx,hi⟩ := ht
  have hh : ∃ y ∈ T.map '' vertices, Allowed (code T k) y x := by
    cases k with
    | none => exact other_vertex hx
    | some j => exact ⟨_,⟨_,vertex_valid j,rfl⟩,Or.inl rfl⟩
  obtain ⟨y,hy,ha⟩ := hh
  refine ⟨mid y x,?_,?_⟩
  · rw [nodes]
    exact ⟨y,hy,x,hx,ha,rfl⟩
  · exact interior_subset (Ω.convex.combo_closure_interior_mem_interior (hc (vertex_mem hy))
      (by rwa [Ω.isOpen.interior_eq]) (by norm_num) (by norm_num) (by norm_num))

end Red

end CNSAV.FEM
