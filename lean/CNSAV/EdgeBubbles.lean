import CNSAV.EdgeInterior
import CNSAV.BubbleDominance

/-! Quadratic bubbles of interior edges. Their supports are confined to the two adjacent closed elements and their traces vanish on the polygon boundary. -/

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

/-- The restriction of a product of two global hats on one triangle. -/
noncomputable def edgeShape (T : Triangle) (x y z : Plane) :=
  T.interpolate (hat x) z*T.interpolate (hat y) z

/-- The restriction has polynomial degree at most two. -/
theorem edgeShape_poly (T : Triangle) (x y : Plane) : Polynomial 2 (edgeShape T x y) :=
  (T.interpolate_scalar _).mul (T.interpolate_scalar _)

/-- Nonzero values can occur only if both endpoints are present. -/
theorem active_ends (h : edgeShape T x y z ≠ 0) (he : x ≠ y) : Ends T x y := by
  rw [edgeShape] at h
  refine ⟨he,?_,?_⟩
  · by_contra hn
    rw [hat_out hn,zero_mul] at h
    exact h rfl
  by_contra hn
  rw [hat_out hn,mul_zero] at h
  exact h rfl

/-- On each incident triangle the edge function lies between zero
and one and dominates the cubic bubble. -/
theorem shape_range (p : Ends T x y) (hz : z ∈ T.cell) :
    T.bubble z ≤ edgeShape T x y z ∧ edgeShape T x y z ∈ Icc (0:ℝ) 1 := by
  obtain ⟨l,m,_,rfl,rfl,h,_⟩ := p.indices
  rw [edgeShape,hat_local,hat_local]
  exact ⟨edge_dominates hz h,mul_nonneg (interval hz l).1 (interval hz m).1,
    mul_le_one₀ (interval hz l).2 (interval hz m).1 (interval hz m).2⟩

/-- Every nonincident cell has a zero restriction on the entire plane. -/
theorem edge_off (hi : Ends (mesh.elem i) x y) (hj : Ends (mesh.elem j) x y)
    (he : i ≠ j) (hk : i₁ ≠ i) (hl : i₁ ≠ j) (z : Plane) :
    edgeShape (mesh.elem i₁) x y z=0 := by
  by_contra hn
  exact hl (unique_incident hi hj (active_ends hn hi.1) he hk.symm)

/-- The conforming physical piece vanishes on the whole exterior,
including shared endpoints on the polygon boundary. -/
theorem edge_zero (hi : Ends (mesh.elem i) x y) (hj : Ends (mesh.elem j) x y)
    (he : i ≠ j) (hz : z ∉ Ω.region) :
    mesh.vertexField (hat x) z*mesh.vertexField (hat y) z=0 := by
  by_contra hn
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hn
  by_cases ha : ∃ k, z ∈ (mesh.elem k).cell
  · obtain ⟨k,hk⟩ := ha
    by_cases hb : k=i
    · subst k
      exact hz (inside_edge hi hj he hk hx hy)
    by_cases hc : k=j
    · subst k
      exact hz (inside_edge hj hi he.symm hk hx hy)
    rw [mesh.vertexField_eq _ k hk,mesh.vertexField_eq _ k hk] at hn
    exact hn (edge_off hi hj he hb hc z)
  exact hx (dif_neg ha)

end Mixed

end CNSAV.Domain
