import CNSAV.ProjectionOrders

/-! Simultaneous fractional estimates at every admissible order with constants fixed before the mesh. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Paper Paper.Partition
variable {κ β A C M r d α G T R ε : ℝ} {e : Element} {B : Radii Ω}
    {l : Level Ω A e} {K : Velocity Ω →L[ℝ] Velocity Ω} {x : Velocity Ω}
open Scale LocalLoad
variable {a b t : ℝ}

/-- Changing the shape bound leaves the cells, the weak Hessians
and all the mixed equations unchanged. -/
theorem Level.LiftAt.original {ha : A ≤ a} {v : l.space.mass}
    (h : (l.enlarge ha).LiftAt K r a v) : l.LiftAt K r a v :=
  ⟨h.mixed,h.first,h.error,h.high,h.hessian,h.gap,h.minimum,h.scaled,h.uniform⟩

/-- The analytical enlargement of a shape bound leaves every physical
inequality unchanged. The constants appearing in those inequalities
are carried back without being increased again. -/
theorem Level.FractionalBounds.original {ha : A ≤ a}
    (h : (l.enlarge ha).FractionalBounds K r a b) : l.FractionalBounds K r a b :=
  ⟨fun v => (h.lift v).original,h.broken.restrict ha,h.continuous,h.high,h.project,h.difference,h.projected,h.weak,h.endpoints,h.mixed,
    h.joint,h.scale⟩

/-- The exact three terms in the strong norm retain their individual
coefficients when the energy coordinate is identified with the gradient. -/
theorem Level.Analysis.joint_bound (m : l.Analysis K r)
    (d : DomainBounds (fields l.boundedness) (sobolev Ω r) r A) (v : l.space.mass) :
    normAt 0 (v : Velocity Ω)+normAt 0 (l.flux v)+‖grad Ω (v : Velocity Ω)‖ ≤
      jointCost r A*‖v‖^(1-1/(1+r))*‖fractional l.space.identify 1 r v‖^(1/(1+r)) := by
  rw [l.gradient]
  exact (l.scheme.joint v).symm.trans_le (m.mesh.joint l.scheme d v)

/-- Assemble the projection, RT, weak and high product inequalities on
one fixed element. The projection input may be nonsolenoidal. -/
theorem ClassicalEstimates.fractional_bounds (p : ClassicalEstimates Ω κ r C)
    (h : FamilyBounds B κ β C M A) (hr : r ∈ Ioo (0:ℝ) (1/2))
    (m : l.Analysis K r) : l.FractionalBounds K r A B.b := by
  have u := p.polygon h hr l.boundedness
  have d := m.mesh.embeddings u
  refine ⟨m.lift_at,broken_scale Ω A hr,p.products h hr l.boundedness,m.mesh.high,?_,?_,fun _ => m.projected,m.weak,
    m.mesh.toRTData.endpoints l.scheme m.mesh.adv,?_,m.joint_bound d,
    m.mesh.fractional u l.scheme m.pressure⟩
  · obtain ⟨_,_,_,_,ext,_⟩ := u.harmonic
    intro y hy
    exact fractional_projection m.mesh.elliptic m.mesh.mixed m.mesh.normsOnDomain
      u.dilations u.convolution u.support u.regular ext hr u.stream m.pressure hy
  · intro t ht v
    rw [l.gradient]
    exact m.mesh.toRTData.difference ht v
  · intro v w
    rw [l.gradient]
    exact m.mesh.product u l.scheme m.pressure v w

/-- One family of order-dependent coefficients works for every mesh
and both mixed pairs. It leaves the fixed spaces, flux and load intact. -/
theorem Literature.all_orders (lit : ClassicalResults Ω) (B : Radii Ω)
    (one : 1 ≤ A) (hb : 0 < β) (hm : PolynomialConstant M) (sol : ∀ x, Stokes x (K x)) :
    ∃ σ : Ioo (0:ℝ) (1/2) → ℝ, ∀ (e : Element) (l : Level Ω A e),
      InfSup l.triangulation e β → ∀ r : Ioo (0:ℝ) (1/2), l.FractionalBounds K r (σ r) B.b := by
  choose C c using fun r : Ioo (0:ℝ) (1/2) => Literature.estimates lit one r r.property
  choose σ h using fun r => family_bounds B A (C r) M hb
  refine ⟨σ,?_⟩
  intro e l inf r
  have m := (c r).at_order (h r) r.property hb sol hm inf
  exact ((c r).fractional_bounds (h r) r.property m).original

end CNSAV.Domain
