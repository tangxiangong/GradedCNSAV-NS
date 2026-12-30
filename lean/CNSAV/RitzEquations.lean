import CNSAV.LevelAnalysis

/-! Physical Ritz projection with both mixed orthogonality equations and the signed Stokes identity. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Paper Paper.Partition
variable {κ β A C M r d α G T R ε : ℝ} {e : Element} {B : Radii Ω}
    {l : Level Ω A e} {K : Velocity Ω →L[ℝ] Velocity Ω} {x : Velocity Ω}
variable {z w u : Velocity Ω} {π q : Scalar Ω} {y : l.space.mass}

/-- Both errors of the stationary mixed projection, tested against
the actual pressure and velocity polynomials of the level. The input
velocity is solenoidal. No derivative of the pressure is needed. -/
def Level.RitzPair (l : Level Ω A e) (z : Velocity Ω) (π : Scalar Ω)
    (w : Velocity Ω) (q : Scalar Ω) : Prop :=
  w ∈ l.space.pair.vel ∧ q ∈ l.space.pair.pres ∧
    (∀ v ∈ l.space.pair.vel, ⟪grad Ω (z-w),grad Ω v⟫=⟪π-q,divergence Ω v⟫) ∧
      ∀ p ∈ l.space.pair.pres, ⟪p,divergence Ω (z-w)⟫=0

/-- The physical velocity belongs to the pressure kernel, and using
the kernel representation loses neither mixed equation. -/
theorem Level.ritz_iff (hz : z ∈ dir Ω) (hf : z ∈ free Ω) :
    l.RitzPair z π w q ↔ ∃ y : l.space.mass, (y : Velocity Ω)=w ∧
      FEM.Mixed l.space.pair z π y q := by
  constructor
  · rintro ⟨hw,hq,he,hd⟩
    have hv (p) (hp : p ∈ l.space.pair.pres) : ⟪p,divergence Ω w⟫=0 := by
      have h := hd _ hp
      rw [map_sub,free_div hz hf,zero_sub,inner_neg_right,neg_eq_zero] at h
      exact h
    obtain ⟨y,hy⟩ := (l.space.pair.range w).mpr ⟨hw,hv⟩
    change (y : Velocity Ω)=w at hy
    subst w
    refine ⟨y,rfl,⟨hz,helm_fixed.mpr hf,?_⟩,hq,he⟩
    intro v
    have h := he _ (l.space.pair.member v)
    have hh : ⟪q,divergence Ω (l.space.mass.subtypeₗᵢ v)⟫=0 :=
      l.space.pair.constraint v hq
    rw [inner_sub_left,hh,sub_zero] at h
    exact h
  rintro ⟨v,rfl,a⟩
  exact ⟨l.space.pair.member _,a.pres,a.orthogonal,fun _ => a.toRitz.divergence⟩

/-- Green's identity with the full pressure gradient gives the
formula for minus the paper's discrete Stokes operator. -/
theorem Level.ritz_image (a : FEM.Ritz l.space.pair z π y)
    (hz : z ∈ strong Ω) (hp : π ∈ scalarFirst Ω false) :
    stokesOperator l.space.identify y=l.projectTo (-laplace Ω z+gradQ Ω π) := by
  apply a.image
  intro v hv
  change ⟪grad Ω z,grad Ω v⟫=⟪-laplace Ω z+gradQ Ω π,v⟫+⟪π,divergence Ω v⟫
  rw [laplace_parts (trace_density Ω) hz hv,inner_add_left,pressure_parts (trace_density Ω) hp hv]
  ring

end CNSAV.Domain
