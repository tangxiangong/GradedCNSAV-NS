import CNSAV.PhysicalLevel
import CNSAV.PressureOverlap
import CNSAV.MorreyTrace
import CNSAV.PolynomialSup

/-! Pointwise velocity and pressure spaces on closed triangles and their relation to the mass classes. -/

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

/-- One component of a physical velocity polynomial. The MINI
coefficient multiplies the barycentric bubble of the actual triangle. -/
def LocalVelocity (e : Element) (T : Triangle) (φ : Plane → ℝ) :=
  match e with
  | .taylorHood => FEM.Polynomial 2 φ
  | .mini => ∃ ψ c, FEM.Polynomial 1 ψ ∧ φ=fun x => ψ x+c*T.bubble x

/-- A no-slip continuous representative that belongs to the actual
local velocity space everywhere on each closed triangle. -/
def VelocityForm (mesh : Triangulation Ω n h A) (e : Element) (v : Velocity Ω) :=
  ∃ f : Plane → Plane, Continuous f ∧ (∀ x ∉ Ω.region, f x=0) ∧ f =ᵐ[area Ω] v ∧
    ∀ i j, ∃ φ, LocalVelocity e (mesh.elem i) φ ∧
      EqOn (fun x => f x j) φ (mesh.elem i).cell

/-- A single continuous pressure on the polygon closure, affine on
each closed triangle, with its physical integral equal to zero. -/
def PressureForm (mesh : Triangulation Ω n h A) (q : Scalar Ω) :=
  q ∈ meanZero Ω ∧ ∃ φ : Plane → ℝ, ContinuousOn φ (closure Ω.region) ∧ φ =ᵐ[area Ω] q ∧
    ∀ i, ∃ ψ, FEM.Polynomial 1 ψ ∧ EqOn φ ψ (mesh.elem i).cell

/-- Local smoothness holds on each full plane before gluing. -/
theorem LocalVelocity.smooth (h : LocalVelocity e T φ) : ContDiff ℝ ∞ φ := by
  cases e with
  | taylorHood => exact (show FEM.Polynomial 2 φ from h).smooth
  | mini =>
    obtain ⟨ψ,c,hψ,rfl⟩ := h
    exact hψ.smooth.add (contDiff_const.mul T.bubble_poly.smooth)

/-- The local velocity constraints used by the weak formulation
are precisely the almost everywhere restrictions of the same polynomials. -/
theorem local_iff : VelocityShape mesh e f ↔ ∀ i j, ∃ φ, LocalVelocity e (mesh.elem i) φ ∧
    (fun x => f x j) =ᵐ[volume.restrict (interior (mesh.elem i).cell)] φ := by
  cases e with
  | taylorHood => rfl
  | mini =>
    constructor
    · intro h i j
      obtain ⟨ψ,c,hψ,he⟩ := h i j
      exact ⟨_,⟨ψ,c,hψ,rfl⟩,he⟩
    · intro h i j
      obtain ⟨_,⟨ψ,c,hψ,rfl⟩,he⟩ := h i j
      exact ⟨ψ,c,hψ,he⟩

/-- An identity of continuous representatives a.e. in an open cell
determines each boundary value, including the vertices. -/
theorem closed_identity (hφ : Continuous φ) (hψ : Continuous ψ)
    (he : φ =ᵐ[volume.restrict (interior T.cell)] ψ) : EqOn φ ψ T.cell := by
  rw [← T.closure_inside]
  exact (Measure.eqOn_open_of_ae_eq he isOpen_interior hφ.continuousOn hψ.continuousOn).of_subset_closure
    hφ.continuousOn hψ.continuousOn subset_closure Subset.rfl

end Conforming

end CNSAV.Domain
