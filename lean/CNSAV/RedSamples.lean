import CNSAV.RedNodes

/-! Common midpoint encoding for vertices on old edges and on internal interfaces. -/

namespace CNSAV.FEM
open Set Metric MeasureTheory Filter Domain
open scoped Topology RealInnerProductSpace
open Fan
namespace Red

variable {Ω : Polygon} {S E F K : Set Plane} {u v w x y z c p q : Plane}
    {a b d s t : ℝ} {L H : Plane →L[ℝ] ℝ} {T U : Triangle} {i j : Fin 2}
variable {h A : ℝ} {n : ℕ} {m : Triangulation Ω n h A}
    {k l : Option (Fin 3)} {f : Plane → ℝ} {a₀ b₀ : Option Plane}

/-- Equality of physical corners is equivalent to equality of the indices. -/
theorem corner_inj (T : Triangle) : Function.Injective (T.map ∘ vertex) :=
  T.bijective.1.comp vertex_inj

/-- The vertices of a midpoint child are exactly the prescribed old pairs. -/
theorem nodes (T : Triangle) (k : Option (Fin 3)) :
    (child T k).map '' vertices=samples (T.map '' vertices) (code T k) := by
  cases k with
  | some i =>
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨_,⟨x,hx,rfl⟩,_,⟨vertex i,vertex_valid i,rfl⟩,Or.inr rfl,(corner T i x).symm⟩
    · rintro ⟨x,hx,y,hy,ha,rfl⟩
      change x=T.map (vertex i) ∨ y=T.map (vertex i) at ha
      rcases ha with rfl|rfl
      · obtain ⟨v,hv,rfl⟩ := hy
        exact ⟨v,hv,(corner T i v).trans (swap _ _)⟩
      · obtain ⟨u,hu,rfl⟩ := hx
        exact ⟨u,hu,corner T i u⟩
  | none =>
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨i,rfl⟩ := (show x ∈ range vertex by rwa [vertex_range])
      obtain ⟨j,hj,_⟩ := third i i
      obtain ⟨k,hk,hkj⟩ := third i j
      exact ⟨_,⟨vertex j,vertex_valid j,rfl⟩,_,⟨vertex k,vertex_valid k,rfl⟩,
        (corner_inj T).ne hkj.symm,(middle T i j k hj.symm hk.symm hkj.symm).symm⟩
    · rintro ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,ha,rfl⟩
      obtain ⟨j,rfl⟩ := (show x ∈ range vertex by rwa [vertex_range])
      obtain ⟨k,rfl⟩ := (show y ∈ range vertex by rwa [vertex_range])
      obtain ⟨i,hj,hk⟩ := third j k
      have hjk : j ≠ k := by rintro rfl; exact ha rfl
      exact ⟨vertex i,vertex_valid i,middle T i j k hj hk hjk⟩

/-- Convexity places every closed child inside the closed parent. -/
theorem inside (T : Triangle) (k : Option (Fin 3)) : (child T k).cell ⊆ T.cell := by
  rw [(child T k).cell_hull,nodes]
  refine convexHull_min ?_ T.convex
  rintro _ ⟨x,hx,y,hy,_,rfl⟩
  exact T.convex (vertex_mem hx) (vertex_mem hy) (by norm_num) (by norm_num) (by norm_num)

end Red

end CNSAV.FEM
