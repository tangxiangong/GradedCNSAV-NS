import CNSAV.DyadicTiles

/-! Geometric patch alignment on the closed triangulation. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
variable {i j k m n : ℕ} {x y z : Plane} {r s t a b c : ℝ} {φ ψ : Plane → ℝ}
    {T : Triangle} {Ω : Polygon}
variable {u v w : Velocity box}
variable {D : Tile (2^k)}

/-- Closure of an affine open triangle includes all three of its sides. -/
theorem triangle_closure (T : Triangle) : closure (interior T.cell)=T.cell :=
  (T.convex.closure_interior_eq_closure_of_nonempty_interior T.open_nonempty).trans
    T.compact.isClosed.closure_eq

/-- The resolved closed patch is a union of closed mesh elements,
including the portion touching the physical boundary. -/
theorem patch_union (hn : n < k) :
    (patch n).cell=⋃ u : {D : Tile (2^k) // interior D.triangle.cell ⊆ patchSet n},
      u.val.triangle.cell := by
  apply Subset.antisymm
  · rw [← triangle_closure]
    apply closure_minimal _ (isClosed_iUnion_of_finite fun i => i.val.triangle.compact.isClosed)
    intro x hx
    have hb : x ∈ closedBox := interior_subset (patch_inside n hx)
    obtain ⟨D,hD⟩ := Tile.cover (by positivity : 0 < 2^k) hb
    rcases resolved hn D with h|h
    · exact mem_iUnion.mpr ⟨⟨D,h⟩,hD⟩
    · rw [← triangle_closure] at hD
      obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp hD (patchSet n) isOpen_interior hx
      exact (disjoint_left.mp h hy' hy).elim
  · apply iUnion_subset
    intro u
    rw [← triangle_closure,← triangle_closure (patch n)]
    exact closure_mono u.property

/-- The entire closed tail triangle lies in the closed corner element. -/
theorem tail_closed (hn : k ≤ n) :
    (patch n).cell ⊆ (corner k).triangle.cell := by
  rw [← triangle_closure,← triangle_closure (corner k).triangle]
  exact closure_mono (tail_corner hn)

end CNSAV.Experiment
