import CNSAV.VertexSlope
import CNSAV.TaylorFields
import CNSAV.BrokenEnergy

/-! Local vertex remainders measured by the same broken Hessian as in the fractional estimate. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {n : ℕ} {h A κ C : ℝ} {mesh : Triangulation Ω n h A}
    {T : Triangle} {E : Type*} [NormedAddCommGroup E]
    {d : Plane → E} {q : Plane → Plane → E} {x y : Plane}
namespace Vertex
variable {f p : Plane → Plane} {g : Plane → Tensor} {M : ℝ}
    {u v : Velocity Ω} {w : MatrixField Ω} {i : Fin n}

/-- The three remainder estimates use the actual weak derivative
and the open-cell differential of the physical weak gradient. -/
theorem remainder_bound (mesh : Triangulation Ω n h A)
    (hu : u ∈ strong Ω) (hc : Continuous f) (he : f =ᵐ[area Ω] u)
    (i : Fin n) {y : Plane} (hy : y ∈ (mesh.elem i).map '' vertices) :
    Integrable (fun x => ‖defect f (rep (grad Ω u)) x y‖^2) (area (mesh.elem i).domain) ∧
    (∫ x, ‖defect f (rep (grad Ω u)) x y‖^2 ∂area (mesh.elem i).domain) ≤
      (Metric.diam (mesh.elem i).domain.region)^4*
        ∫ x, ‖rep (differential mesh (grad Ω u)) x‖^2 ∂area (mesh.elem i).domain := by
  let G := grad Ω u
  let H := differential mesh G
  let T := mesh.elem i
  have ha : f =ᵐ[area T.domain] rep u :=
    ae_restrict_of_ae_restrict_of_subset (mesh.inside i) (he.trans (rep_ae u).symm)
  have hm : MemLp f 2 (area T.domain) := ((rep_mem u).restrict _).ae_eq ha.symm
  have hd : WeakDerivative T.domain.region f (fun x => action.flip (rep G x)) :=
    ((gradient_weak (dir_first _ hu.1)).restrict (mesh.inside i)).congr ha.symm EventuallyEq.rfl
  have hh : CellDerivative mesh G H := by
    unfold H G
    rw [(strong_cells mesh hu).value]
    exact strong_cells mesh hu
  obtain ⟨z,hz,rfl⟩ := hy
  exact Taylor.physical (L := action.flip) hc.continuousOn hm action_bound
    (rep_integrable G) (rep_integrable H) ((rep_mem G).restrict _) ((rep_mem H).restrict _)
    hd (hh i) (T.vertex_closed hz)

end Vertex

end CNSAV.Domain
