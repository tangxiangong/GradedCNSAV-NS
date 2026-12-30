import CNSAV.IncidentIndices

/-! Bounded overlap of pairs of neighboring cells selected within two edge crossings. This counting argument is independent of angles and mesh diameter. -/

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

/-- A cell and all other cells sharing a complete edge with it. -/
noncomputable def ringCells (mesh : Triangulation Ω n h A) (i : Fin n) :=
  insert i (Finset.univ.filter (Joined mesh i))

/-- A ring consists of the center and its edge neighbors. -/
theorem ring_iff : j ∈ ringCells mesh i ↔ j=i ∨ Joined mesh i j := by
  simp [ringCells]

/-- Membership of one edge ring is symmetric. -/
theorem ring_swap (p : j ∈ ringCells mesh i) : i ∈ ringCells mesh j := by
  rw [ring_iff] at p ⊢
  exact p.imp Eq.symm Joined.symm

/-- Every triangle has at most three distinct neighbors. -/
theorem ring_card (mesh : Triangulation Ω n h A) (i : Fin n) :
    (ringCells mesh i).card ≤ 4 := by
  let f (j : Fin n) := if h : Joined mesh i j then h.face.choose else (0 : Fin 3)
  have hh (j) (h : Joined mesh i j) : AtFace (mesh.elem i) (mesh.elem j) (f j) := by
    rw [show f j=h.face.choose from dif_pos h]
    exact h.face.choose_spec
  have hc : (Finset.univ.filter (Joined mesh i)).card ≤ Finset.univ.card (α := Fin 3) := by
    apply Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _)
    intro j hj k hk e
    have hp := (Finset.mem_filter.mp hj).2
    have hq := (Finset.mem_filter.mp hk).2
    exact (hh k hq).unique (e ▸ hh j hp) hq.1 hp.1
  exact (Finset.card_insert_le _ _).trans (by simpa using Nat.succ_le_succ hc)

/-- The two-ring patch centered at a fixed element. -/
noncomputable def patch (mesh : Triangulation Ω n h A) (i : Fin n) :=
  (ringCells mesh i).biUnion (ringCells mesh)

/-- Pairs attached to neighboring centers contribute at most sixteen
terms on any fixed triangle, with repetitions allowed. -/
theorem patch_card (mesh : Triangulation Ω n h A) (i : Fin n) :
    (patch mesh i).card ≤ 16 := by
  refine Finset.card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _j ∈ ringCells mesh i, 4 := Finset.sum_le_sum fun j _ => ring_card mesh j
    _ = (ringCells mesh i).card*4 := by simp
    _ ≤ 16 := by have := ring_card mesh i; omega

end Mixed

end CNSAV.Domain
