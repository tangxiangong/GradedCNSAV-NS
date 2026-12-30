import CNSAV.RitzEquations
import CNSAV.MixedEndpoints

/-! Physical mixed projection and common velocity and pressure error estimates. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Paper Paper.Partition
variable {κ β A C M r d α G T R ε : ℝ} {e : Element} {B : Radii Ω}
    {l : Level Ω A e} {K : Velocity Ω →L[ℝ] Velocity Ω} {x : Velocity Ω}
variable {z w u : Velocity Ω} {π q : Scalar Ω} {y : l.space.mass}

/-- Mass, gradient and pressure estimates for one and the same
mixed projection. The strong endpoint includes the projected
negative Laplacian and pressure gradient with their exact signs. -/
structure Level.RitzBounds (l : Level Ω A e) (z : Velocity Ω) (π : Scalar Ω)
    (w : Velocity Ω) (q : Scalar Ω) : Prop where
  /-- Approximate both unknowns by arbitrary conforming trials. -/
  best : ∀ v ∈ l.space.pair.vel, ∀ p ∈ l.space.pair.pres,
    ‖grad Ω (z-w)‖+‖π-q‖ ≤ mixedFactor A*(‖grad Ω (z-v)‖+‖π-p‖)
  /-- The duality argument gains a diameter in the velocity mass. -/
  dual : ‖z-w‖ ≤ 2*A^2*l.size*(‖grad Ω (z-w)‖+‖π-q‖)
  /-- The endpoint using only energy and pressure mass. -/
  first : ‖grad Ω (z-w)‖+‖π-q‖ ≤ mixedFactor A*(‖grad Ω z‖+‖π‖) ∧
    ‖z-w‖+l.size*‖grad Ω (z-w)‖ ≤ ritzCost A*l.size*(‖grad Ω z‖+‖π‖)
  /-- One extra weak derivative of each input yields the second order. -/
  second : z ∈ strong Ω → π ∈ (pressure Ω).space →
    ‖grad Ω (z-w)‖+‖π-q‖ ≤ mixedFactor A*(A*l.size)*(strongNorm z+(‖π‖+‖gradQ Ω π‖)) ∧
    ‖z-w‖+l.size*‖grad Ω (z-w)‖ ≤ ritzCost A*l.size^2*(strongNorm z+(‖π‖+‖gradQ Ω π‖)) ∧
    stokesOperator l.space.identify (l.projectTo w)=l.projectTo (-laplace Ω z+gradQ Ω π)

/-- Recover the mixed solution uniquely on the original polynomial
pair. In particular the pressure is unique in the normalized space. -/
theorem Level.Analysis.ritz_pair (m : l.Analysis K r) (hz : z ∈ dir Ω) (hf : z ∈ free Ω)
    (π : Scalar Ω) :
    ∃! p : Velocity Ω × Scalar Ω, l.RitzPair z π p.1 p.2 := by
  obtain ⟨v,hv⟩ := l.space.pair.ritz hz (helm_fixed.mpr hf) π
  obtain ⟨p,hp⟩ := hv.mixed
  refine ⟨⟨v,p⟩,(Level.ritz_iff hz hf).mpr ⟨v,rfl,hp⟩,?_⟩
  rintro ⟨w,q⟩ h
  obtain ⟨y,hy,ha⟩ := (Level.ritz_iff hz hf).mp h
  obtain ⟨hy',hq⟩ := ha.unique m.mesh.mixed.stable hp
  exact Prod.ext (hy.symm.trans (congrArg Subtype.val hy')) hq

set_option maxHeartbeats 450000 in
private theorem mixed_endpoints (m : l.Analysis K r) (v : l.space.mass)
    (b : FEM.Mixed l.space.pair z π v q) : l.RitzBounds z π v q := by
  have ha := zero_le_one.trans m.mesh.elliptic.one
  have hv : l.projectTo (v : Velocity Ω)=v := project_embed l.space.mass.subtypeₗᵢ v
  have hm := b.mass m.mesh.elliptic m.mesh.mixed
  have hf := b.first m.mesh.mixed.stable ha
  have hr := b.toRitz.rough m.mesh.elliptic m.mesh.mixed
  refine ⟨?_,hm,⟨hf,hr⟩,?_⟩
  · intro u hu p hp
    have h := b.quasi_optimal m.mesh.mixed.stable ha hp hu
    exact h
  intro hz hp
  have hs := b.second m.mesh.mixed ha hz hp
  have ht := b.toRitz.strong m.mesh.elliptic m.mesh.mixed hz hp
  refine ⟨hs,ht,?_⟩
  exact (congrArg (stokesOperator l.space.identify) hv).trans
    (Level.ritz_image (l := l) (y := v) b.toRitz hz hp.1)

/-- Transfer the two abstract mixed estimates and the strong
identity to the physical pair, retaining its original pressure. -/
theorem Level.Analysis.ritz_bounds (m : l.Analysis K r) (hz : z ∈ dir Ω) (hf : z ∈ free Ω)
    (a : l.RitzPair z π w q) : l.RitzBounds z π w q := by
  obtain ⟨v,rfl,b⟩ := (Level.ritz_iff hz hf).mp a
  exact mixed_endpoints m v b

end CNSAV.Domain
