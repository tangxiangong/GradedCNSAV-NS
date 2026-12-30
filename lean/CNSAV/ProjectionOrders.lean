import CNSAV.PhysicalProjection
import CNSAV.IntrinsicProduct
import CNSAV.BrokenScale
import CNSAV.LiftDetails

/-! The complete fractional projection and product estimates at one order on the physical trial spaces. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Paper Paper.Partition
variable {κ β A C M r d α G T R ε : ℝ} {e : Element} {B : Radii Ω}
    {l : Level Ω A e} {K : Velocity Ω →L[ℝ] Velocity Ω} {x : Velocity Ω}
open Scale LocalLoad
variable {a b t : ℝ}

/-- Projected and unprojected inequalities at p=1+r. The two real
parameters a and b are fixed outside the choice of triangulation. -/
structure Level.FractionalBounds (l : Level Ω A e)
    (K : Velocity Ω →L[ℝ] Velocity Ω) (r a b : ℝ) : Prop where
  /-- Mixed lift and all K-functional bounds for the given discrete velocity. -/
  lift : ∀ v : l.space.mass, l.LiftAt K r a v
  /-- Full broken estimate and arbitrary fixed-degree inverse inequalities. -/
  broken : BrokenScale Ω A r
  /-- The continuous estimates hold before restricting the fields to the trial spaces. -/
  continuous : Products Ω r a
  /-- The fractional K norm controls the ordinary high-order norm. -/
  high : ∀ v : l.space.mass, (v : Velocity Ω) ∈ (sobolev Ω r).high.space ∧
    (sobolev Ω r).high.size v ≤ embeddingCost r a*‖fractional l.space.identify 1 r v‖
  /-- There is no solenoidality restriction on the input to the mass projection. -/
  project : ∀ u ∈ (sobolev Ω r).low.space,
    ‖fractional l.space.identify 0 r (l.projectTo u)‖ ≤
      fractionalCost a b*(sobolev Ω r).low.size u
  /-- For t=2/q this includes both q=2 and the supremum endpoint. -/
  difference : ∀ t ∈ Icc (0:ℝ) 1, ∀ v : l.space.mass,
    normAt t (l.flux v-(v : Velocity Ω)) ≤ rtUniform a*l.size^t*‖grad Ω (v : Velocity Ω)‖
  /-- Every finite exponent, with a constant selected independently of the mesh. -/
  projected : ∀ t ∈ Ioc (0:ℝ) 1, ∀ v : l.space.mass,
    normAt t (l.flux v) ≤ fluxCost Ω a t*‖v‖^t*‖grad Ω (v : Velocity Ω)‖^(1-t)
  /-- Both stages of the weak product estimate in L⁴. -/
  weak : ∀ v w : l.space.mass, negativeNorm l.space.identify (l.convection v w) ≤
      normAt (1/2) (l.flux v)*normAt (1/2) (w : Velocity Ω) ∧
    normAt (1/2) (l.flux v)*normAt (1/2) (w : Velocity Ω) ≤
      rtGN (1/2) a*a*Real.sqrt (‖v‖*‖grad Ω (v : Velocity Ω)‖*
        ‖w‖*‖grad Ω (w : Velocity Ω)‖)
  /-- The minimum uses the original two supremum factors with constant one. -/
  endpoints : ∀ v w : l.space.mass, negativeNorm l.space.identify (l.convection v w) ≤
    min (‖v‖*normAt 0 (w : Velocity Ω)) (normAt 0 (l.flux v)*‖w‖)
  /-- The projected high product costs only the conforming supremum and the first derivative. -/
  mixed : ∀ v w : l.space.mass, ‖fractional l.space.identify 0 r (l.convection v w)‖ ≤
    productCost r a b*(normAt 0 (v : Velocity Ω)+‖grad Ω (v : Velocity Ω)‖)*
      ‖fractional l.space.identify 1 r w‖
  /-- The three strong norms are bounded at the same interpolation exponent. -/
  joint : ∀ v : l.space.mass,
    normAt 0 (v : Velocity Ω)+normAt 0 (l.flux v)+‖grad Ω (v : Velocity Ω)‖ ≤
      jointCost r a*‖v‖^(1-1/(1+r))*‖fractional l.space.identify 1 r v‖^(1/(1+r))
  /-- The entire set of power tests, finite-exponent and shifted-load estimates. -/
  scale : Fractional l.space.identify l.convection l.joint (fractional l.space.identify 1 r)
    (fractional l.space.identify 0 r) (1+r) (meshCost r a b)

end CNSAV.Domain
