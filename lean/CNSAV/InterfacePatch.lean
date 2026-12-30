import CNSAV.TwoRings
import CNSAV.TwoNeighbors
import CNSAV.EdgeBubbles

/-! One local Taylor–Hood test per triangle, attached to a common edge on its two-ring patch. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {x y z c : Plane} {φ : Plane → ℝ} {f : Plane → Plane}
    {s t a C : ℝ} {p q : Scalar Ω} {u v : Velocity Ω} {B : Radii Ω}
variable {n : ℕ} {h A κ : ℝ} {mesh : Triangulation Ω n h A}
    {T U : Triangle} {i j : Fin n} {ψ : Plane → ℝ} {r d M : ℝ}
    {b g w : Plane} {e : Element} {k : Plane → ℝ}
namespace Mixed
open Fan
variable {l m r₁ : Fin 3} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Plane → ℝ} {p₀ : Plane}
open scoped Classical
variable {D : Set Plane} {I : Set (Fin n)} {i₁ i₂ i₃ : Fin n} {k₁ k₂ k₃ : Fin 3}

/-- A common edge of two cells. The left cell may be the cell i
being tested or any one of its neighbors. -/
structure Interface (mesh : Triangulation Ω n h A) (i : Fin n) where
  /-- First incident element. -/
  left : Fin n
  /-- Second incident element. -/
  right : Fin n
  /-- Location relative to the cell being tested. -/
  near : i ∈ ringCells mesh left
  /-- The incidences are distinct. -/
  ne : left ≠ right
  /-- First endpoint. -/
  start : Plane
  /-- Second endpoint. -/
  stop : Plane
  /-- The left incidence is an actual edge. -/
  first : Ends (mesh.elem left) start stop
  /-- The right incidence is the same edge. -/
  second : Ends (mesh.elem right) start stop

namespace Interface
variable (a : Interface mesh i)

/-- The scalar shape of this test on the j-th element. -/
noncomputable def piece (j : Fin n) := edgeShape (mesh.elem j) a.start a.stop

/-- A common edge determines an actual adjacency. -/
theorem adjacent : Joined mesh a.left a.right := ⟨a.ne,_,_,a.first,a.second⟩

/-- Only the two incident elements support the shape. -/
theorem off (hl : j ≠ a.left) (hr : j ≠ a.right) (z : Plane) : a.piece j z=0 :=
  edge_off a.first a.second a.ne hl hr z

/-- A triangle can receive contributions only from tests indexed
by the elements of its own two-ring patch. -/
theorem support (hz : a.piece j z ≠ 0) : i ∈ patch mesh j := by
  have h : j=a.left ∨ j=a.right := by
    by_contra hn
    exact hz (a.off (not_or.mp hn).1 (not_or.mp hn).2 z)
  apply Finset.mem_biUnion.mpr
  refine ⟨a.left,ring_swap (ring_iff.mpr ?_),a.near⟩
  rcases h with hl|hr
  · exact Or.inl hl
  · rw [hr]
    exact Or.inr a.adjacent

/-- The separate polynomial restrictions of the product match the
global hats exactly on each closed triangle. -/
theorem agree (hz : z ∈ (mesh.elem j).cell) :
    mesh.vertexField (hat a.start) z*mesh.vertexField (hat a.stop) z=a.piece j z := by
  rw [mesh.vertexField_eq _ j hz,mesh.vertexField_eq _ j hz]
  rfl

end Interface

end Mixed

end CNSAV.Domain
