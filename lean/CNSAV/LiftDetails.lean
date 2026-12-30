import CNSAV.RitzLift

/-! Detailed Ritz lift bounds including the scaled K minimum at the physical mesh diameter. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Paper Paper.Partition
variable {κ β A C M r d α G T R ε : ℝ} {e : Element} {B : Radii Ω}
    {l : Level Ω A e} {K : Velocity Ω →L[ℝ] Velocity Ω} {x : Velocity Ω}
variable {z w u : Velocity Ω} {π q : Scalar Ω} {y : l.space.mass}
open Scale

/-- Strong, broken and fractional estimates for one lift of one
discrete velocity. The physical mesh supplies the diameter in the
K functional, including at the two endpoint orders. -/
structure Level.LiftAt (l : Level Ω A e) (K : Velocity Ω →L[ℝ] Velocity Ω)
    (r a : ℝ) (v : l.space.mass) : Prop where
  /-- The full unprojected force drives the mixed solve and the
  same velocity is recovered by the Ritz projection. -/
  mixed : let f : Velocity Ω := stokesOperator l.space.identify v
    K f ∈ strong Ω ∧ K f ∈ free Ω ∧ ∃ π ∈ (pressure Ω).space,
      -laplace Ω (K f)+gradQ Ω π=f ∧
      strongNorm (K f)+(‖π‖+‖gradQ Ω π‖) ≤ a*‖stokesOperator l.space.identify v‖ ∧
      ∃! q, l.RitzPair (K f) π v q
  /-- First-order bound for the linear lifting operator. -/
  first : ‖grad Ω (K (stokesOperator l.space.identify v))‖ ≤ liftCost a*‖l.space.identify.symm v‖
  /-- The second-order Ritz error and the gradient-only estimate. -/
  error : let f := stokesOperator l.space.identify v
    ‖K f-v‖+l.size*‖grad Ω (K f-v)‖ ≤ gapCost a*l.size^2*‖f‖ ∧
    gapCost a*l.size^2*‖f‖ ≤ gapCost a*a*l.size*‖l.space.identify.symm v‖
  /-- The strong high norm of the lift itself. -/
  high : let z := K (stokesOperator l.space.identify v)
    z ∈ (sobolev Ω r).high.space ∧
      (sobolev Ω r).high.size z ≤ liftHighCost a*‖fractional l.space.identify 1 r v‖
  /-- The broken Hessian of the difference is taken cell by cell. -/
  hessian : let f := stokesOperator l.space.identify v
    let w := K f-v
    ‖grad Ω w‖+l.size*brokenHessian l.triangulation w ≤ derivativeCost a*l.size*‖f‖
  /-- Before the K-functional estimate, the difference gains the
  exact power of h multiplying the discrete stiffness norm. -/
  gap : let f := stokesOperator l.space.identify v
    let w := K f-v
    w ∈ (sobolev Ω r).high.space ∧ (sobolev Ω r).high.size w ≤
      brokenCost r a*derivativeCost a*l.size^(1-r)*‖f‖
  /-- At the minimizing trial the mesh-length factor cancels. -/
  minimum : l.size*‖stokesOperator l.space.identify v‖ ≤
    (a+1)*Real.sqrt (ksq l.space.identify 1 l.size v)
  /-- The spectral power bounds the rescaled minimum. -/
  scaled : l.size^(-r)*Real.sqrt (ksq l.space.identify 1 l.size v) ≤
    (Real.sqrt (normal r))⁻¹*‖fractional l.space.identify 1 r v‖
  /-- The combined estimate is uniform over the meshes. -/
  uniform : (sobolev Ω r).high.size (K (stokesOperator l.space.identify v)-v) ≤
    brokenCost r a*derivativeCost a*(a+1)*(Real.sqrt (normal r))⁻¹*
      ‖fractional l.space.identify 1 r v‖

/-- The continuous inverse on the original polygon gives the full
chain of bounds for the physical mixed pair. -/
theorem Level.Analysis.lift_at (m : l.Analysis K r) (v : l.space.mass) : l.LiftAt K r A v := by
  have hr := m.mesh.exponent
  have hs : r ∈ Ioo (0:ℝ) 1 := ⟨hr.1,by linarith [hr.2]⟩
  let a := m.mesh.elliptic
  let d := m.mesh.mixed
  have ha := zero_lt_one.trans_le a.one
  refine ⟨m.ritz_lift v,lift_first a d v,⟨lift_error a d v,?_⟩,
    lift_fractional m.mesh.normsOnDomain a d v,lift_hessian a d m.mesh.broken v,
    lift_gap_stiff a d m.mesh.broken m.mesh.differenceSpaces hr v,stiffness_at_h a d v,?_,
    (lift_gap a d m.mesh.broken m.mesh.differenceSpaces hr v).2⟩
  · exact (show gapCost A*l.size^2*‖stokesOperator l.space.identify v‖ =
      gapCost A*l.size*(l.size*‖stokesOperator l.space.identify v‖) by ring).trans_le
      ((mul_le_mul_of_nonneg_left (d.image ha.le v) (mul_nonneg (gapCost_pos ha).le d.pos.le)).trans_eq
        (by ring))
  rw [← norm_power l.space.identify 1 hs v]
  exact scaled_key d hs v

end CNSAV.Domain
