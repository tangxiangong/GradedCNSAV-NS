import CNSAV.RedTrace
import CNSAV.RedSeparate

/-! Uniqueness of a child from its physical node set, by the original corner hat functions. -/

namespace CNSAV.FEM
open Set Metric MeasureTheory Filter Domain
open scoped Topology RealInnerProductSpace
open Fan
namespace Red

variable {Ω : Polygon} {S E F K : Set Plane} {u v w x y z c p q : Plane}
    {a b d s t : ℝ} {L H : Plane →L[ℝ] ℝ} {T U : Triangle} {i j : Fin 2}
variable {h A : ℝ} {n : ℕ} {m : Triangulation Ω n h A}
    {k l : Option (Fin 3)} {f : Plane → ℝ} {a₀ b₀ : Option Plane}

/-- A child containing an old vertex among its nodes is precisely the
corner child associated with that vertex. -/
theorem unique_corner (i : Fin 3) (hx : T.map (vertex i) ∈ (child T k).map '' vertices) :
    k=some i := by
  classical
  let p := T.map (vertex i)
  let f := fun z => if z=p then (1:ℝ) else 0
  rw [nodes] at hx
  obtain ⟨x,hx,y,hy,ha,he⟩ := hx
  have eq := value f hx hy
  rw [he,T.interpolate_vertex f (vertex_valid i)] at eq
  have hc : code T k=some p := by
    by_contra hn
    change 2*f p=f x+f y at eq
    rcases no_double ha hn with h|h <;> simp [f,h] at eq <;> split at eq <;> norm_num at eq
  cases k with
  | none => contradiction
  | some j => exact congrArg some (corner_inj T (Option.some.inj hc))

/-- A corner belongs to its own contracted triangle. -/
theorem fixed_node (T : Triangle) (i : Fin 3) :
    T.map (vertex i) ∈ (child T (some i)).map '' vertices :=
  ⟨_,vertex_valid i,(corner T i _).trans (repeat_mid _)⟩

/-- Distinct children of the same triangle have distinct node sets. -/
theorem nodes_inj (T : Triangle) :
    Function.Injective (fun k => (child T k).map '' vertices) := by
  intro k l he
  change (child T k).map '' vertices=(child T l).map '' vertices at he
  cases k with
  | some i => exact (unique_corner i (he ▸ fixed_node T i : _ ∈ (child T l).map '' vertices)).symm
  | none =>
    cases l with
    | none => rfl
    | some i => exact unique_corner i (by rw [he]; exact fixed_node T i)

end Red

end CNSAV.FEM
