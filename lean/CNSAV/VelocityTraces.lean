import CNSAV.ClassicalElements
import CNSAV.VertexInterpolation

/-! Equivalence of the weakly conforming and continuous no-slip velocity spaces for both elements. -/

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
namespace Conforming
open Domain.Mixed
variable {l : Level Ω A e} {a₁ : Fin 2}

/-- The inverse bound gives the L⁴ membership needed to identify
a continuous representative. No uniform L⁴ bound is used here. -/
theorem gradient_four (hv : v ∈ dir Ω) (hp : VelocityShape mesh e (rep v)) :
    grad Ω v ∈ finiteAt Ω Tensor (1/2) := by
  obtain ⟨P,ref⟩ := polynomial_constant
  obtain ⟨i,_⟩ := mesh.largest
  have ha := (mesh.shape i).one
  have hc := ref.vector.one
  have h₁ : A ≤ 2*A*P := by nlinarith
  have geom := mesh.geometry h₁ ref le_rfl
  exact finite_of_sup (polynomial_sup (z := grad Ω v) geom ref.tensor
    ((polynomial_gradient (dir_first Ω hv) hp.cubic).mono (by decide))).1 _

/-- Every weak discrete velocity has a globally continuous zero
extension with the correct pointwise local polynomials and conversely. -/
theorem velocity_iff :
    v ∈ dir Ω ∧ VelocityShape mesh e (rep v) ↔ VelocityForm mesh e v := by
  constructor
  · rintro ⟨hv,hp⟩
    obtain ⟨f,hf,he⟩ := continuous_of_four hv (gradient_four hv hp)
    refine ⟨f,hf,continuous_exterior hf he,EventuallyEq.trans (ae_restrict_of_ae he) (rep_ae v),?_⟩
    intro i j
    obtain ⟨φ,hφ,h⟩ := local_iff.mp hp i j
    refine ⟨φ,hφ,closed_identity (by fun_prop) hφ.smooth.continuous ?_⟩
    filter_upwards [ae_restrict_of_ae he,h] with x h₁ h₂
    rwa [h₁]
  · rintro ⟨f,_,hz,he,hp⟩
    choose p hs h using hp
    have he' (i j) :
        (fun x => rep v x j) =ᵐ[volume.restrict (interior (mesh.elem i).cell)] p i j := by
      filter_upwards [ae_restrict_mem isOpen_interior.measurableSet,
        cell_rep mesh v i,ae_restrict_of_ae_restrict_of_subset (mesh.inside i) he] with x hx hu hv
      rw [hu,← hv]
      exact h i j (interior_subset hx)
    refine ⟨?_,local_iff.mpr fun i j => ⟨p i j,hs i j,he' i j⟩⟩
    have hg (j : Fin 2) : coord Ω j v ∈ scalarFirst Ω true := by
      refine glued_first (mesh := mesh) (p := fun i => p i j) (f := fun x => f x j)
        (fun i => (hs i j).smooth) (fun i => h i j) ?_ ?_
      · intro _ x hx
        change f x j=0
        rw [hz x hx]
        rfl
      · intro i
        exact EventuallyEq.trans (ae_restrict_of_ae (coord_rep v j)) (he' i j)
    refine ⟨assemble (fun p : Fin 2 × Fin 2 => coord Ω p.2 (gradQ Ω (coord Ω p.1 v))),
      fun i j => ?_⟩
    rw [coord_assemble]
    exact scalar_trace (hg i) j

end Conforming

end CNSAV.Domain
