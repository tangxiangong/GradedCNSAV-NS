import CNSAV.RedChildren

/-! Midpoint description of the four children by unordered pairs of old physical vertices. -/

namespace CNSAV.FEM
open Set Metric MeasureTheory Filter Domain
open scoped Topology RealInnerProductSpace
open Fan
namespace Red

variable {Ω : Polygon} {S E F K : Set Plane} {u v w x y z c p q : Plane}
    {a b d s t : ℝ} {L H : Plane →L[ℝ] ℝ} {T U : Triangle} {i j : Fin 2}
variable {h A : ℝ} {n : ℕ} {m : Triangulation Ω n h A}
    {k l : Option (Fin 3)} {f : Plane → ℝ} {a₀ b₀ : Option Plane}

/-- Arithmetic midpoint of two physical vertices, allowing repetition. -/
noncomputable def mid (x y : Plane) := (1/2:ℝ) • x+(1/2:ℝ) • y

/-- Swapping the endpoints has no effect. -/
theorem swap (x y : Plane) : mid x y=mid y x := add_comm _ _

/-- A repeated vertex represents the vertex itself. -/
theorem repeat_mid (x : Plane) : mid x x=x := by unfold mid; module

/-- The affine transformation commutes with midpoint formation. -/
theorem map_mid (T : Triangle) (x y : Plane) :
    T.map (mid x y)=mid (T.map x) (T.map y) := by
  unfold mid Triangle.map
  rw [map_add,map_smul,map_smul]
  module

/-- The corner child is the contraction towards the old corner. -/
theorem corner (T : Triangle) (i : Fin 3) (x : Plane) :
    (child T (some i)).map x=mid (T.map x) (T.map (vertex i)) := by
  rw [at_parent,← map_mid]
  rfl

/-- The middle child sends a vertex to the midpoint of the opposite edge. -/
theorem middle (T : Triangle) (i j k : Fin 3) (hi : i ≠ j) (hj : i ≠ k) (hk : j ≠ k) :
    (child T none).map (vertex i)=mid (T.map (vertex j)) (T.map (vertex k)) := by
  rw [at_parent,← map_mid]
  congr 1
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [ratio,offset,vertex,mid] at hi hj hk ⊢
  all_goals module

/-- Physical label of a corner child, or no label for the central child. -/
noncomputable def code (T : Triangle) (k : Option (Fin 3)) := k.map (T.map ∘ vertex)

/-- Each new vertex represents a pair containing the distinguished corner,
or a pair of distinct vertices for the middle child. -/
def Allowed : Option Plane → Plane → Plane → Prop
  | none,x,y => x ≠ y
  | some p,x,y => x=p ∨ y=p

/-- Every represented midpoint uses old nodes from the same element. -/
def samples (E : Set Plane) (a₀ : Option Plane) : Set Plane :=
  {z | ∃ x ∈ E, ∃ y ∈ E, Allowed a₀ x y ∧ mid x y=z}

/-- Choose the third index, distinct from either prescribed one. -/
theorem third (i j : Fin 3) : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
  revert i j
  decide

end Red

end CNSAV.FEM
