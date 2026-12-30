import CNSAV.RedSeparate
import CNSAV.RedTrace

/-! Compatibility across old and new interfaces, including adjacent parents with different local numbering. -/

namespace CNSAV.FEM
open Set Metric MeasureTheory Filter Domain
open scoped Topology RealInnerProductSpace
open Fan
namespace Red

variable {Ω : Polygon} {S E F K : Set Plane} {u v w x y z c p q : Plane}
    {a b d s t : ℝ} {L H : Plane →L[ℝ] ℝ} {T U : Triangle} {i j : Fin 2}
variable {h A : ℝ} {n : ℕ} {m : Triangulation Ω n h A}
    {k l : Option (Fin 3)} {f : Plane → ℝ} {a₀ b₀ : Option Plane}

/-- Equality of the old conforming traces forces a point of intersection
to lie on the shared face of the children. -/
theorem overlap (hx : x ∈ (child T k).cell) (hy : x ∈ (child U l).cell)
    (hm : ∀ f : Plane → ℝ, T.interpolate f x=U.interpolate f x) :
    x ∈ convexHull ℝ ((child T k).map '' vertices ∩ (child U l).map '' vertices) := by
  obtain ⟨f,d,hl,hr,he⟩ := weights (U.map '' vertices) (code T k) (code U l)
  rw [(child T k).cell_hull,nodes] at hx
  rw [(child U l).cell_hull,nodes] at hy
  have hl' : ∀ z ∈ samples (T.map '' vertices) (code T k), 2*T.interpolate f z ≤ d := by
    rintro _ ⟨u,hu,v,hv,ha,rfl⟩
    rw [value f hu hv]
    exact hl u v ha
  have hr' : ∀ z ∈ samples (U.map '' vertices) (code U l), d ≤ 2*U.interpolate f z := by
    rintro _ ⟨u,hu,v,hv,ha,rfl⟩
    rw [value f hu hv]
    exact hr u hu v hv ha
  have eq : 2*T.interpolate f x=d :=
    le_antisymm (upper hl' hx) (by rw [hm]; exact lower hr' hy)
  rw [nodes,nodes]
  refine common hl' hx eq ?_
  rintro _ ⟨u,hu,v,hv,ha,rfl⟩ e
  rw [value f hu hv] at e
  obtain ⟨h₁,h₂,h₃⟩ := he u v ha e
  exact ⟨u,h₁,v,h₂,h₃,rfl⟩

/-- Every pair of children of any conforming triangulation intersect
in exactly the convex hull of their common physical vertices. -/
theorem face (m : Triangulation Ω n h A) (i j : Fin n) (k l : Option (Fin 3)) :
    (child (m.elem i) k).cell ∩ (child (m.elem j) l).cell=
      convexHull ℝ ((child (m.elem i) k).map '' vertices ∩ (child (m.elem j) l).map '' vertices) := by
  apply Subset.antisymm
  · rintro z ⟨hx,hy⟩
    exact overlap hx hy (fun f => Triangle.interpolate_match m f i j
      (inside _ _ hx) (inside _ _ hy))
  · rw [(child (m.elem i) k).cell_hull,(child (m.elem j) l).cell_hull]
    exact subset_inter (convexHull_mono inter_subset_left) (convexHull_mono inter_subset_right)

end Red

end CNSAV.FEM
