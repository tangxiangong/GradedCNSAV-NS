import CNSAV.ClassicalPair
import CNSAV.ClassicalStream

/-! Pointwise finite element spaces and mass characterizations for each realization of the method. -/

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

/-- Identification of the fields in a level with the pointwise
definitions in the paper, covering both velocity spaces and the
constrained flux projection. -/
structure Description (l : Level Ω A e) : Prop where
  /-- Full no-slip velocity space before discrete pressure elimination. -/
  velocity : ∀ v, v ∈ l.space.pair.vel ↔ VelocityForm l.triangulation e v
  /-- Full normalized continuous pressure space. -/
  pressure : ∀ q, q ∈ l.space.pair.pres ↔ PressureForm l.triangulation q
  /-- Kernel described by all physical pressure tests. -/
  kernel : ∀ v, v ∈ l.space.mass ↔ KernelForm l.triangulation e v
  /-- Orthogonality on the discrete kernel, for every mass load. -/
  mass : ∀ u v, l.lift u=v ↔ KernelForm l.triangulation e v ∧
    ∀ w, KernelForm l.triangulation e w → ⟪u-v,w⟫=0
  /-- Orthogonality against the entire classical solenoidal RT₁ space. -/
  flux : ∀ u v, l.flux u=v ↔ FluxForm l.triangulation v ∧
    ∀ w, FluxForm l.triangulation w → ⟪u-v,w⟫=0
  /-- Exact image of the zero-trace continuous piecewise quadratics. -/
  stream : ∀ v, FluxForm l.triangulation v ↔
    ∃! q, StreamForm l.triangulation q ∧ rotation Ω (gradQ Ω q)=v
  /-- The single stiffness form used for the flux solves. -/
  poisson : ∀ u, ∃ q, (StreamForm l.triangulation q ∧
        ∀ z, StreamForm l.triangulation z → ⟪gradQ Ω q,gradQ Ω z⟫=⟪u,rotation Ω (gradQ Ω z)⟫) ∧
      rotation Ω (gradQ Ω q)=l.flux u ∧
      ∀ y, StreamForm l.triangulation y →
        (∀ z, StreamForm l.triangulation z → ⟪gradQ Ω y,gradQ Ω z⟫=⟪u,rotation Ω (gradQ Ω z)⟫) →
        y=q

/-- Every level of the actual mixed method has the stated pointwise
spaces and both projections with their original ambient domains. -/
theorem describe (l : Level Ω A e) : Description l :=
  ⟨velocity_space l,pressure_space l,kernel_space l,fun u _ => physical_lift l u,
    fun u _ => physical_flux l u,fun _ => stream_range,stream_projection l⟩

end Conforming

end CNSAV.Domain
