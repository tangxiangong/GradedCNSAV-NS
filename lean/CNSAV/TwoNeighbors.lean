import CNSAV.EdgeConnectivity

/-! Two consecutive interior edges near every cell of a mesh with at least three cells. No condition on boundary vertices is imposed. -/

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

/-- A middle triangle with two different neighbors can be found at
distance at most one from each prescribed triangle. The prescribed
triangle belongs to the selected triple. -/
theorem two_neighbors (mesh : Triangulation Ω n h A) (hn : 3 ≤ n) (i : Fin n) :
    ∃ j l m, Joined mesh j l ∧ Joined mesh j m ∧ l ≠ m ∧ (i=j ∨ i=l) := by
  have spare (i j : Fin n) : ∃ k, k ≠ i ∧ k ≠ j := by
    obtain ⟨l,hl,hu,hv⟩ : ∃ l : ℕ, l < 3 ∧ l ≠ i.val ∧ l ≠ j.val := by
      by_cases h₀ : 0=i.val ∨ 0=j.val
      · by_cases h₁ : 1=i.val ∨ 1=j.val
        · exact ⟨2,by omega⟩
        exact ⟨1,by omega⟩
      exact ⟨0,by omega⟩
    exact ⟨⟨l,hl.trans_le hn⟩,fun e => hu (congrArg Fin.val e),fun e => hv (congrArg Fin.val e)⟩
  obtain ⟨j₀,hj₀,_⟩ := spare i i
  obtain ⟨u,hu,j,hj,he⟩ := edge_cut (I := {i}) mesh ⟨i,rfl⟩ ⟨j₀,hj₀⟩
  obtain rfl : u=i := hu
  obtain ⟨v,hv,hv'⟩ := spare u j
  obtain ⟨w,hw,k,hk,hf⟩ := edge_cut (I := {u,j}) mesh ⟨u,Or.inl rfl⟩
    ⟨v,fun h => h.elim hv hv'⟩
  rcases hw with e|e
  · subst w
    exact ⟨u,j,k,he,hf,fun h => hk (Or.inr h.symm),Or.inl rfl⟩
  obtain rfl : w=j := e
  exact ⟨w,u,k,he.symm,hf,fun h => hk (Or.inl h.symm),Or.inr rfl⟩

end Mixed

end CNSAV.Domain
