import CNSAV.VertexInterpolation
import CNSAV.TriangleDomain

/-! A single mass velocity in the original zero-trace weak graph for agreeing smooth element pieces. -/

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

/-- A vertex or edge of a closed triangle cannot be strictly inside a
different triangle of the same partition. -/
theorem exclude (hne : i ≠ j) (hx : x ∈ (mesh.elem i).cell) :
    x ∉ interior (mesh.elem j).cell := by
  intro hy
  rw [← (mesh.elem i).closure_inside] at hx
  obtain ⟨y,hj,hi⟩ := mem_closure_iff.mp hx _ isOpen_interior hy
  exact Set.disjoint_left.mp (mesh.disjoint hne) hi hj

/-- Agreement on the closed cells and a zero exterior value imply that
the element pieces assemble into the no-slip velocity space. -/
theorem glued_velocity {P : Fin n → Plane → Plane} (mesh : Triangulation Ω n h A)
    (hs : ∀ i, ContDiff ℝ ∞ (P i)) (he : ∀ i, EqOn f (P i) (mesh.elem i).cell)
    (hz : ∀ x ∉ Ω.region, f x=0) :
    ∃ w ∈ dir Ω, ∀ i, rep w =ᵐ[volume.restrict (interior (mesh.elem i).cell)] P i := by
  obtain ⟨w,hw⟩ := continuous_pieces mesh (fun i => (hs i).continuous)
  refine ⟨w,?_,hw⟩
  have h (i : Fin 2) : coord Ω i w ∈ scalarFirst Ω true := by
    apply glued_first (mesh := mesh) (p := fun k x => P k x i)
      (f := fun x => f x i) (fun k => (contDiff_piLp _).mp (hs k) i)
    · exact fun k _ hx => congrArg (fun a : Plane => a i) (he k hx)
    · intro _ x hx
      rw [hz x hx]
      rfl
    · intro k
      exact EventuallyEq.trans (ae_restrict_of_ae (coord_rep w i))
        ((hw k).mono fun _ hh => congrArg (fun a : Plane => a i) hh)
  refine ⟨assemble (fun p : Fin 2 × Fin 2 => coord Ω p.2 (gradQ Ω (coord Ω p.1 w))),
    fun i j => ?_⟩
  rw [coord_assemble]
  exact scalar_trace (h i) j

end Mixed

end CNSAV.Domain
