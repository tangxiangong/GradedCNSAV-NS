import CNSAV.PhysicalRitz

/-! Physical mixed projection estimates at both regularity endpoints. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Paper Paper.Partition
variable {κ β A C M r d α G T R ε : ℝ} {e : Element} {B : Radii Ω}
    {l : Level Ω A e} {K : Velocity Ω →L[ℝ] Velocity Ω} {x : Velocity Ω}
variable {z w u : Velocity Ω} {π q : Scalar Ω} {y : l.space.mass}

/-- Mixed projection and pressure estimates on the actual velocity
and pressure spaces of the given level. -/
structure Level.RitzTheory (l : Level Ω A e) : Prop where
  /-- Existence and uniqueness of the physical mixed pair. -/
  solve : ∀ z ∈ dir Ω, z ∈ free Ω → ∀ π ∈ meanZero Ω,
    ∃! p : Velocity Ω × Scalar Ω, l.RitzPair z π p.1 p.2
  /-- Coupled bounds, including both pressure errors and the strong identity. -/
  estimates : ∀ z ∈ dir Ω, z ∈ free Ω → ∀ π ∈ meanZero Ω, ∀ w q,
    l.RitzPair z π w q → l.RitzBounds z π w q
  /-- First-order mass projection at the energy endpoint. -/
  projection : ∀ z ∈ dir Ω, z ∈ free Ω →
    ‖z-(l.projectTo z : Velocity Ω)‖+l.size*‖grad Ω (z-l.projectTo z)‖ ≤
      projectionCost A*l.size*‖grad Ω z‖

/-- Obtain both Ritz orders and the full first-endpoint mass
estimate for the pressure kernel without invoking a pressure-free
continuous load identity. -/
theorem Level.Analysis.ritz (m : l.Analysis K r) : l.RitzTheory :=
  ⟨fun _ h hf π _ => m.ritz_pair h hf π,
    fun _ h hf _ _ _ _ => m.ritz_bounds h hf,
    fun _ h hf => projection_rough m.mesh.elliptic m.mesh.mixed h (helm_fixed.mpr hf)⟩

end CNSAV.Domain
