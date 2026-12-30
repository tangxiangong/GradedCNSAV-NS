import CNSAV.VertexRemainder
import CNSAV.VertexEstimate
import CNSAV.VertexInterpolation
import CNSAV.MorreyTrace

/-! An explicit nodal interpolation constant valid for either shape space on every admissible mesh. -/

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
open Scale

/-- Sum a local mass error estimate on the open triangles. The
same coefficient multiplies the global norm with no cell count. -/
theorem sum_cells {F : Type*} [NormedAddCommGroup F]
    (mesh : Triangulation Ω n h A) {z : Mass Ω E} {t : Mass Ω F}
    (hc : 0 ≤ C)
    (ha : ∀ i, (∫ x, ‖rep z x‖^2 ∂area (mesh.elem i).domain) ≤
      C^2*∫ x, ‖rep t x‖^2 ∂area (mesh.elem i).domain) : ‖z‖ ≤ C*‖t‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,← cell_masses (mesh := mesh) (u := fun _ => rep z) (fun _ => EventuallyEq.rfl),
    ← cell_masses (mesh := mesh) (u := fun _ => rep t) (fun _ => EventuallyEq.rfl),
    Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => ha i

/-- Bound the true gradient error using the representation of the
nodal field on each triangle. This also proves uniformity for any
shape bound κ independent of the analytical constant A. -/
theorem gradient_error (shape : ∀ i, (mesh.elem i).Shape h κ)
    (hu : u ∈ strong Ω) (hc : Continuous f) (he : f =ᵐ[area Ω] u) (hv : v ∈ dir Ω)
    (hp : ∀ i, rep v =ᵐ[area (mesh.elem i).domain] (mesh.elem i).interpolate f) :
    ‖grad Ω (v-u)‖ ≤ 14*κ*h*strongNorm u := by
  obtain ⟨k,_⟩ := mesh.largest
  have hh := (shape k).pos
  have hk := zero_lt_one.trans_le (shape k).one
  have hm : 0 ≤ 14*κ*h := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (strong_hessian mesh hu) hm)
  apply sum_cells (t := differential mesh (grad Ω u)) mesh hm
  intro i
  have hd := (mesh.elem i).diam_domain.le.trans (mesh.diameter i)
  refine estimate (f := f) (g := rep (grad Ω u)) (shape i) hd
    (integral_nonneg fun _ => sq_nonneg _) (cell_integrable _ mesh i) ?_
    (fun _ => remainder_bound mesh hu hc he i)
  have hj := gradient_cell (mesh := mesh) (l := i) (dir_first _ hv)
    ((mesh.elem i).interpolate_field f).smooth (hp i)
  rw [map_sub]
  exact EventuallyEq.trans (ae_restrict_of_ae (rep_sub _ _)) (hj.sub EventuallyEq.rfl)

/-- Ciarlet's order-one seminorm estimate here follows from the
actual vertex interpolant and the weak remainder on each triangle.
Only the polygon interpolation at index one half is used. -/
theorem interpolation (a : OrdinaryInterpolation Ω (1/2) C) (hc : 0 ≤ C)
    (shape : ∀ i, (mesh.elem i).Shape h κ) (ha : 14*κ ≤ A) :
    VelocityInterpolation mesh := by
  intro u hu
  obtain ⟨f,hf,hz,he⟩ := a.nodal_values hc hu
  obtain ⟨v,hv,hn,hp⟩ := vertex_velocity mesh hf.continuousOn hz he
  refine ⟨v,hv,hn,(gradient_error shape hu hf he hv hp).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha mesh.pos.le)
    ((norm_nonneg _).trans (strong_lower _))

end Vertex

end CNSAV.Domain
