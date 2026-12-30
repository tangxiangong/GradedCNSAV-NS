import CNSAV.OppositeSigns
import CNSAV.Elements

/-! Positive quadratic edge bubbles for a common edge are supported inside the open polygon, including when all three vertices lie on its boundary. -/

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

/-- Every point on the common face lies in both closed cells. -/
theorem Opposite.foot (p : Opposite T x y l) (q : Ends U x y)
    (hz : z ∈ T.cell) (he : bary T l z=0) : z ∈ U.cell := by
  obtain ⟨u,v,hu,hv,huv,hl,hv'⟩ := p
  obtain ⟨_,⟨b,hb⟩,c,hc⟩ := q
  rw [cell_iff]
  intro j
  rw [bary_expand T U]
  refine Finset.sum_nonneg fun i _ => ?_
  rcases exhaustive huv hl hv' i with hi|hi|hi
  · rw [hi,hu,← hb]
    exact mul_nonneg (interval hz _).1 (interval (node_mem _ _) _).1
  · rw [hi,hv,← hc]
    exact mul_nonneg (interval hz _).1 (interval (node_mem _ _) _).1
  rw [hi,he,zero_mul]

/-- A point with both endpoint hats nonzero has positive weights
at both endpoints, with strict inequalities on a neighborhood. -/
theorem Opposite.endpoint_near (p : Opposite (mesh.elem i) x y l)
    (hz : z ∈ (mesh.elem i).cell) (hx : mesh.vertexField (hat x) z ≠ 0)
    (hy : mesh.vertexField (hat y) z ≠ 0) :
    ∀ᶠ v in 𝓝 z, ∀ k, k ≠ l → 0 < bary (mesh.elem i) k v := by
  obtain ⟨a,b,rfl,rfl,h,h₁,h₂⟩ := p
  rw [mesh.vertexField_eq _ i hz,hat_local] at hx hy
  apply eventually_all.mpr
  intro k
  by_cases hk : k=l
  · exact Eventually.of_forall fun _ he => (he hk).elim
  have he : bary (mesh.elem i) k z ≠ 0 := by
    rcases exhaustive h h₁ h₂ k with rfl|rfl|e
    · exact hx
    · exact hy
    exact (hk e).elim
  exact ((bary_cont _ _).continuousAt.eventually
    (lt_mem_nhds ((interval hz k).1.lt_of_ne he.symm))).mono fun _ hh _ => hh

/-- On a shared edge the two closed elements cover a full neighborhood
of every point where both endpoint hats are active. -/
theorem inside_edge (hi : Ends (mesh.elem i) x y) (hj : Ends (mesh.elem j) x y)
    (hne : i ≠ j) (hz : z ∈ (mesh.elem i).cell)
    (hx : mesh.vertexField (hat x) z ≠ 0) (hy : mesh.vertexField (hat y) z ≠ 0) :
    z ∈ Ω.region := by
  obtain ⟨l,p⟩ := hi.opposite
  obtain ⟨m,q⟩ := hj.opposite
  have he := p.endpoint_near hz hx hy
  by_cases ha : bary (mesh.elem i) l z=0
  · have hf := q.endpoint_near (p.foot hj hz ha) hx hy
    have h : z ∈ interior (closure Ω.region) := by
      apply mem_interior_iff_mem_nhds.mpr
      refine (he.and hf).mono ?_
      intro v hv
      rcases le_total 0 (bary (mesh.elem i) l v) with hl|hl
      · apply mesh.cell_subset i
        exact (cell_iff _ _).mpr fun k => if e : k=l then e.symm ▸ hl else (hv.1 k e).le
      have hm : 0 ≤ bary (mesh.elem j) m v := by
        rw [p.change q]
        exact mul_nonneg_of_nonpos_of_nonpos hl (p.negative q (mesh.disjoint hne)).le
      apply mesh.cell_subset j
      exact (cell_iff _ _).mpr fun k => if e : k=m then e.symm ▸ hm else (hv.2 k e).le
    rw [Ω.convex.interior_closure_eq_interior_of_nonempty_interior
      (by rw [Ω.isOpen.interior_eq]; exact Ω.nonempty),Ω.isOpen.interior_eq] at h
    exact h
  apply mesh.inside i
  apply strict_cell
  intro k
  by_cases e : k=l
  · rw [e]
    exact (interval hz _).1.lt_of_ne (Ne.symm ha)
  exact he.self_of_nhds k e

end Mixed

end CNSAV.Domain
