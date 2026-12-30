import CNSAV.OppositeSigns

/-! The opposite index identifies the physical interface even with arbitrary and reflected local orderings. -/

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

/-- If two local indices avoid the opposite vertex they give exactly
the prescribed common edge, with either ordering. -/
theorem Opposite.transfer (p : Opposite T x y r₁) (q : Ends U x y)
    (hl : l ≠ r₁) (hm : m ≠ r₁) (hne : l ≠ m) :
    Ends U (node T l) (node T m) := by
  obtain ⟨a,b,ha,hb,he,hu,hv⟩ := p
  have h (j : Fin 3) (hj : j ≠ r₁) : node T j ∈ range (node U) := by
    rcases exhaustive he hu hv j with h|h|h
    · rw [h,ha]
      exact q.2.1
    · rw [h,hb]
      exact q.2.2
    exact (hj h).elim
  exact ⟨(node_inj _).ne hne,h _ hl,h _ hm⟩

/-- Each neighbor has a label from the three local faces. -/
def AtFace (T U : Triangle) (a : Fin 3) :=
  ∃ x y, Opposite T x y a ∧ Ends U x y

/-- Choose a face opposite a local vertex for an actual neighbor. -/
theorem Joined.face (h : Joined mesh i j) : ∃ a, AtFace (mesh.elem i) (mesh.elem j) a := by
  obtain ⟨_,x,y,p,q⟩ := h
  obtain ⟨a,r⟩ := p.opposite
  exact ⟨a,x,y,r,q⟩

/-- An incident face supplies the endpoints in the desired ordering. -/
theorem AtFace.ends (p : AtFace T U r₁) (hl : l ≠ r₁) (hm : m ≠ r₁) (he : l ≠ m) :
    Ends U (node T l) (node T m) := by
  obtain ⟨_,_,a,b⟩ := p
  exact a.transfer b hl hm he

/-- Distinct neighbors cannot use the same local face. -/
theorem AtFace.unique (a : AtFace (mesh.elem i) (mesh.elem j) l)
    (b : AtFace (mesh.elem i) (mesh.elem i₁) l) (hj : i ≠ j) (hk : i ≠ i₁) :
    i₁=j := by
  obtain ⟨x,y,⟨u,v,hu,hv,he,h₁,h₂⟩,q⟩ := a
  have p := b.ends h₁.symm h₂.symm he
  rw [hu,hv] at p
  exact unique_incident ⟨q.1,⟨_,hu⟩,_,hv⟩ q p hj hk

end Mixed

end CNSAV.Domain
