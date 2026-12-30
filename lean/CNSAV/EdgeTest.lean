import CNSAV.MixedWeights

/-! The Taylor–Hood pressure test as a sum of affine nodal hats times affine vector fields, with zero boundary trace. -/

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

/-- Data for a tangential edge field directed from p towards a second node.
It depends only on the two physical nodes and their pressure values. -/
noncomputable def tangent (F : Plane → ℝ) (p y : Plane) := (F y-F p) • (y-p)

/-- Quadratic contribution at an interior vertex, vanishing for boundary vertices. -/
noncomputable def row (Ω : Polygon) (T : Triangle) (F : Plane → ℝ) (p x : Plane) : Plane :=
  if p ∈ Ω.region then T.interpolate (hat p) x • T.interpolate (tangent F p) x else 0

/-- Local degree-two pressure test on the closed cell. -/
noncomputable def edgeTest (Ω : Polygon) (T : Triangle) (F : Plane → ℝ) (x : Plane) :=
  ∑ l, row Ω T F (node T l) x

/-- Each retained row is the product of two affine factors. -/
theorem row_poly (Ω : Polygon) (T : Triangle) (F : Plane → ℝ) (p : Plane) :
    PolyField 2 (row Ω T F p) := by
  intro j
  by_cases h : p ∈ Ω.region
  · simp only [row,if_pos h,PiLp.smul_apply,smul_eq_mul]
    exact (T.interpolate_scalar _).mul (T.interpolate_field _ j)
  · simp only [row,if_neg h,PiLp.zero_apply]
    exact (FEM.Polynomial.constant _).mono (by decide)

/-- The sum is a Taylor–Hood polynomial on the physical element. -/
theorem edge_poly (Ω : Polygon) (T : Triangle) (F : Plane → ℝ) :
    PolyField 2 (edgeTest Ω T F) := by
  intro j
  simp only [edgeTest,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,PiLp.add_apply]
  exact (row_poly Ω T F _ j).add ((row_poly Ω T F _ j).add (row_poly Ω T F _ j))

/-- The finite set of physical vertices, without multiplicities. -/
noncomputable def sites (mesh : Triangulation Ω n h A) : Finset Plane :=
  Finset.univ.biUnion fun i => Finset.univ.image (node (mesh.elem i))

/-- A global representative, built before selecting incident cells. -/
noncomputable def edges (mesh : Triangulation Ω n h A) (F : Plane → ℝ) (x : Plane) :=
  ∑ p ∈ sites mesh, if p ∈ Ω.region then
    mesh.vertexField (hat p) x • mesh.vertexField (tangent F p) x else 0

/-- Incident triangles use the same physical edge vectors. -/
theorem edges_cell (mesh : Triangulation Ω n h A) (F : Plane → ℝ) (i : Fin n) :
    EqOn (edges mesh F) (edgeTest Ω (mesh.elem i) F) (mesh.elem i).cell := by
  intro x hx
  simp only [edges,mesh.vertexField_eq _ i hx,edgeTest]
  change (∑ p ∈ sites mesh, row Ω (mesh.elem i) F p x)=_
  rw [← Finset.sum_image (f := fun p => row Ω (mesh.elem i) F p x) (node_inj _).injOn]
  symm
  apply Finset.sum_subset
  · intro p hp
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hp⟩
  · intro p _ hp
    have hn : p ∉ range (node (mesh.elem i)) := by simpa using hp
    simp [row,hat_out hn]

/-- Only interior vertices initiate rows, so every boundary trace vanishes. -/
theorem edges_zero (mesh : Triangulation Ω n h A) (F : Plane → ℝ) (hx : x ∉ Ω.region) :
    edges mesh F x=0 := by
  apply Finset.sum_eq_zero
  intro p _
  split
  · rename_i hp
    have he : ∀ z ∉ Ω.region, hat p z=0 := by
      intro z hz
      exact if_neg (show z ≠ p from fun e => hz (e.symm ▸ hp))
    rw [mesh.vertexField_zero he hx,zero_smul]
  · rfl

end Mixed

end CNSAV.Domain
