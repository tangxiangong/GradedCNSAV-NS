import CNSAV.RTEdgeClasses

/-! Products of two conforming vertex hats separate a single unordered physical edge. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace Raviart
variable {x y z v w : Plane} {f g : Plane → Plane} {T : Triangle}
    {i j : Fin 3} {s t a b c M : ℝ} {φ ψ : Plane → ℝ}
    {n : ℕ} {h A κ : ℝ} {mesh : Triangulation Ω n h A}
variable {d e k : Fin n × Fin 3} {V : Fin n → Plane → ℝ}

/-- Nodal data of a single scalar hat centered at `x`. -/
noncomputable def marker (x : Plane) (y : Plane) := by
  classical
  exact if y=x then (1:ℝ) else 0

/-- The local polynomial of the hat centered at the prescribed physical vertex. -/
noncomputable def hat (mesh : Triangulation Ω n h A) (x : Plane) (i : Fin n) :=
  (mesh.elem i).interpolate (marker x)

/-- The nodal basis function restricts to an affine scalar on each closed cell. -/
theorem hat_smooth (mesh : Triangulation Ω n h A) (x : Plane) (i : Fin n) :
    ContDiff ℝ ∞ (hat mesh x i) :=
  ((mesh.elem i).interpolate_scalar _).smooth

/-- Barycentric restriction of a nodal basis function to an oriented edge. -/
theorem hat_on_edge (mesh : Triangulation Ω n h A) (x : Plane) (e : Fin n × Fin 3) (t : ℝ) :
    hat mesh x e.1 (param mesh e t)=
      (1-t)*marker x (initial mesh e)+t*marker x (terminal mesh e) := by
  rw [combination,hat,Triangle.interpolate_combo _ _ _ _ (by ring),initial,terminal,
    Triangle.interpolate_vertex _ _ (side_vertices _).1,
    Triangle.interpolate_vertex _ _ (side_vertices _).2.1,smul_eq_mul,smul_eq_mul]

/-- The product has no trace along a nonincident edge. -/
theorem hats_zero (he : e ∉ incident mesh d) (t : ℝ) :
    hat mesh (initial mesh d) e.1 (param mesh e t)*
      hat mesh (terminal mesh d) e.1 (param mesh e t)=0 := by
  classical
  rw [hat_on_edge,hat_on_edge]
  have hd := distinct mesh d
  rw [incident_iff,ends,ends,Set.pair_eq_pair_iff] at he
  have h : (initial mesh e ≠ initial mesh d ∧ terminal mesh e ≠ initial mesh d) ∨
      (initial mesh e ≠ terminal mesh d ∧ terminal mesh e ≠ terminal mesh d) := by
    grind
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> simp [marker,h₁,h₂]

/-- The two hats have the same product on all occurrences in an edge class. -/
theorem hats_active (he : e ∈ incident mesh d) (t : ℝ) :
    hat mesh (initial mesh d) e.1 (param mesh e t)*
      hat mesh (terminal mesh d) e.1 (param mesh e t)=t*(1-t) := by
  classical
  rw [hat_on_edge,hat_on_edge]
  have hd := distinct mesh d
  rcases Set.pair_eq_pair_iff.mp (incident_iff.mp he) with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
    simp [marker,h₁,h₂,hd,hd.symm,mul_comm]

end Raviart

end CNSAV.Domain
