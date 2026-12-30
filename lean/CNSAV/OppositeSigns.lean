import CNSAV.OppositeNode

/-! A shared edge has opposite inward directions. This fact rules out a third incident triangle on the same edge. -/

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

/-- Interior points are strictly positive in every barycentric
coordinate, also for elements with negative orientation. -/
theorem strict_bary (hx : x ∈ interior T.cell) (l : Fin 3) : 0 < bary T l x := by
  obtain ⟨y,rfl⟩ := T.bijective.2 x
  obtain ⟨hp,hq,hr⟩ := (reference_open _).mp ((T.map_inside _).mp hx)
  fin_cases l <;> norm_num [bary,Triangle.coordinate,Triangle.map] <;> linarith

/-- The opposite-coordinate change has a negative sign. Otherwise
the two open triangles overlap near the common edge midpoint. -/
theorem Opposite.negative (p : Opposite T x y l) (q : Opposite U x y m)
    (hd : Disjoint (interior T.cell) (interior U.cell)) :
    bary U m (node T l) < 0 := by
  by_contra! hn
  have hp : 0 < bary U m (node T l) := hn.lt_of_ne (by
    intro e
    have hh := p.reciprocal q
    rw [← e,mul_zero] at hh
    exact zero_ne_one hh)
  have hz : (1/2:ℝ) • x+(1/2:ℝ) • y ∈ closure (interior T.cell) := by
    rw [T.closure_inside]
    obtain ⟨i,j,rfl,rfl,_⟩ := p
    exact T.convex (node_mem _ _) (node_mem _ _) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨z,hz,he⟩ := ((mem_closure_iff_frequently.mp hz).and_eventually q.near).exists
  apply disjoint_left.mp hd hz
  apply strict_cell
  intro k
  by_cases h : k=m
  · rw [h,p.change q]
    exact mul_pos (strict_bary hz _) hp
  exact he _ h

/-- Three pairwise different triangles with disjoint interiors cannot
share the same two vertices. This uses no manifold assumption. -/
theorem unique_incident (hi : Ends (mesh.elem i) x y)
    (hj : Ends (mesh.elem j) x y) (hk : Ends (mesh.elem i₁) x y)
    (he : i ≠ j) (hf : i ≠ i₁) : i₁=j := by
  by_contra hn
  obtain ⟨a,p⟩ := hi.opposite
  obtain ⟨b,q⟩ := hj.opposite
  obtain ⟨c,r⟩ := hk.opposite
  have hp := p.negative q (mesh.disjoint he)
  have hq := r.negative q (mesh.disjoint hn)
  have hr := r.negative p (mesh.disjoint hf.symm)
  rw [p.change q] at hq
  exact hq.not_ge (mul_nonneg_of_nonpos_of_nonpos hr.le hp.le)

end Mixed

end CNSAV.Domain
