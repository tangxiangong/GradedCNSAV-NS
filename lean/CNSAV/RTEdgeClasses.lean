import CNSAV.VertexValues
import CNSAV.NormalCoordinates

/-! Grouping all oriented element edges by their unordered pair of physical vertices. -/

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

/-- Initial vertex in the boundary orientation of the owning reference cell. -/
noncomputable def initial (mesh : Triangulation Ω n h A) (d : Fin n × Fin 3) :=
  (mesh.elem d.1).map (side d.2).1

/-- Final vertex in the boundary orientation of the owning reference cell. -/
noncomputable def terminal (mesh : Triangulation Ω n h A) (d : Fin n × Fin 3) :=
  (mesh.elem d.1).map (side d.2).2

/-- The physical parametrization of an occurrence of an edge. -/
noncomputable def param (mesh : Triangulation Ω n h A) (d : Fin n × Fin 3) :=
  (mesh.elem d.1).point d.2

/-- Physical outward normal scaled by edge length, including the orientation sign. -/
noncomputable def outward (mesh : Triangulation Ω n h A) (d : Fin n × Fin 3) :=
  (mesh.elem d.1).normal d.2

/-- An orientation-independent geometric key for the edge. -/
def ends (mesh : Triangulation Ω n h A) (d : Fin n × Fin 3) : Set Plane :=
  {initial mesh d,terminal mesh d}

/-- All occurrences of the same physical edge in the mesh. -/
noncomputable def incident (mesh : Triangulation Ω n h A) (d : Fin n × Fin 3) := by
  classical
  exact Finset.univ.filter (fun e => ends mesh e=ends mesh d)

/-- Equality of vertex pairs characterizes the incident edges. -/
theorem incident_iff : e ∈ incident mesh d ↔ ends mesh e=ends mesh d := by
  classical
  simp [incident]

/-- Each reference side has distinct endpoints in the reference vertex set. -/
theorem side_vertices (j : Fin 3) :
    (side j).1 ∈ vertices ∧ (side j).2 ∈ vertices ∧ (side j).1 ≠ (side j).2 := by
  have h₀ : axis 0 ≠ 0 := by
    intro h
    have he := congrArg (fun v : Plane => v 0) h
    simp [axis] at he
  have h₁ : axis 1 ≠ 0 := by
    intro h
    have he := congrArg (fun v : Plane => v 1) h
    simp [axis] at he
  have h₂ : axis 0 ≠ axis 1 := by
    intro h
    have he := congrArg (fun v : Plane => v 0) h
    simp [axis] at he
  change (side j).1 ∈ ({0,axis 0,axis 1} : Set Plane) ∧
    (side j).2 ∈ ({0,axis 0,axis 1} : Set Plane) ∧ _
  fin_cases j <;> simp [side,h₀,h₁,h₂,Ne.symm h₀]

/-- Nondegeneracy of the frame keeps the physical endpoints distinct. -/
theorem distinct (mesh : Triangulation Ω n h A) (d : Fin n × Fin 3) :
    initial mesh d ≠ terminal mesh d :=
  (mesh.elem d.1).bijective.1.ne (side_vertices _).2.2

/-- Barycentric coordinates along the entire supporting line. -/
theorem combination (mesh : Triangulation Ω n h A) (d : Fin n × Fin 3) (t : ℝ) :
    param mesh d t=(1-t) • initial mesh d+t • terminal mesh d := by
  unfold param Triangle.point Triangle.edge initial terminal
  module

/-- The only change of parametrization inside a class is reversal. -/
theorem orientations (he : e ∈ incident mesh d) :
    param mesh e=param mesh d ∨ param mesh e=fun t => param mesh d (1-t) := by
  rcases Set.pair_eq_pair_iff.mp (incident_iff.mp he) with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · left
    funext t
    rw [combination,combination,h₁,h₂]
  · right
    funext t
    rw [combination,combination,h₁,h₂,sub_sub_cancel,add_comm]

/-- It suffices to cancel the sum over each geometric edge.
No assumption about the number of incident cells enters this step. -/
theorem sum_incident (mesh : Triangulation Ω n h A) (w : Fin n × Fin 3 → ℝ)
    (hw : ∀ d, ∑ e ∈ incident mesh d, w e=0) : ∑ e, w e=0 := by
  classical
  have he : ∀ e ∈ Finset.univ, ends mesh e ∈ Finset.univ.image (ends mesh) :=
    fun e h => Finset.mem_image_of_mem _ h
  rw [← Finset.sum_fiberwise_of_maps_to he w]
  apply Finset.sum_eq_zero
  intro y hy
  obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hy
  exact hw d

end Raviart

end CNSAV.Domain
