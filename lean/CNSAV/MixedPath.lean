import CNSAV.LevelAnalysis
import CNSAV.MixedEvolution
import CNSAV.Schedule
import CNSAV.ExactUniqueness

/-! The unique mixed semidiscrete path and its exponential scalar equation for the original velocity space. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Paper Paper.Partition
variable {κ β A C M r d α G T R ε : ℝ} {e : Element} {B : Radii Ω}
    {l : Level Ω A e} {K : Velocity Ω →L[ℝ] Velocity Ω} {x : Velocity Ω}
    {g : Schedule T α G} {f : ℝ → Velocity Ω}

/-- The pressure and velocity on a level, with the initial projection
and both mixed equations. -/
structure MixedPath (l : Level Ω A e) (x : Velocity Ω) where
  /-- Velocity in the discrete solenoidal kernel. -/
  velocity : ℝ → l.space.mass
  /-- Pressure with the original zero-mean constraint. -/
  pressure : ℝ → Scalar Ω
  /-- The original equations at all times. -/
  equations : MixedEvolution l.space.pair l.flux x (fun s => velocity s) pressure

/-- Skewness follows from the physical projection and zero-trace test
density even without a regularity or approximation theorem. -/
theorem Level.skew (l : Level Ω A e) (y z : l.space.mass) :
    ⟪l.convection y z,z⟫=0 := by
  linarith only [l.scheme.antisymmetric (advection _ (Domain.skew (trace_density Ω))) y z z]

/-- Global existence in mixed coordinates, by the finite-dimensional
energy identity followed by recovery of the pressure. -/
theorem Level.mixed_path (l : Level Ω A e) (x : Velocity Ω) :
    Nonempty (MixedPath l x) := by
  obtain ⟨w,flow,_⟩ := Flow.exists_unique l.space.identify l.convection l.skew (l.projectTo x)
  obtain ⟨p,hp⟩ := l.scheme.mixed l.space.pair flow
  exact ⟨w,p,hp⟩

namespace MixedPath
variable (w : MixedPath l x)

/-- The mass projection of the mixed equation is exactly the
Galerkin ODE used to derive the integral reference. -/
theorem flow : Flow l.space.identify l.convection (l.projectTo x) w.velocity := by
  have h := w.equations.projected l.scheme (advection _ (Domain.skew (trace_density Ω)))
  have he : (fun s => project l.space.mass.subtypeₗᵢ (w.velocity s : Velocity Ω))=w.velocity :=
    funext (fun s => l.fixed (w.velocity s))
  rw [he] at h
  exact h

/-- Pressure uniqueness uses the inf-sup test. Velocity uniqueness
is obtained by projecting any two mixed solutions. -/
theorem unique (m : l.Analysis K r) (v : MixedPath l x) : w=v := by
  have h := (Flow.exists_unique l.space.identify l.convection l.skew
    (l.projectTo x)).unique w.flow v.flow
  obtain ⟨y,p,hp⟩ := w
  obtain ⟨z,q,hq⟩ := v
  change y=z at h
  subst z
  have he := hp.pressure_unique hq m.mesh.mixed.stable
  subst q
  rfl

/-- Exact evolution with the exponential factor in the velocity
equation and convective work on the scalar right-hand side. -/
theorem exponential (γ t : ℝ) :
    HasDerivAt w.velocity
      (-stokesOperator l.space.identify (w.velocity t)-
        (Real.exp (γ*t)*exactSAV γ t) • l.convection (w.velocity t) (w.velocity t)) t ∧
    HasDerivAt (exactSAV γ) (Real.exp (γ*t)*
      ⟪l.convection (w.velocity t) (w.velocity t),w.velocity t⟫-γ*exactSAV γ t) t := by
  have he : Real.exp (γ*t)*exactSAV γ t=1 := by
    rw [exactSAV,← Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero]
  constructor
  · have hh : (Real.exp (γ*t)*exactSAV γ t) • l.convection (w.velocity t) (w.velocity t) =
        l.convection (w.velocity t) (w.velocity t) := by
      rw [he]
      exact one_smul ℝ _
    rw [hh]
    exact w.flow.ode t
  rw [l.skew (w.velocity t) (w.velocity t),mul_zero,zero_sub]
  have h := ((hasDerivAt_id' t).const_mul (-γ)).exp
  convert h using 1
  unfold exactSAV
  ring

/-- Every time derivative satisfies the uniform weighted estimates
with the projected mass replaced by the norm of the fixed datum. -/
theorem all_orders (a : ClassicalEstimates Ω κ r C) (b : FamilyBounds B κ β C M A)
    (m : l.Analysis K r) (j : ℕ) (t : ℝ) (ht : 0 < t) :
    let c := Flow.pointCap j (meshCost r A B.b) (‖x‖^2)
    t^j*‖iteratedDeriv j w.velocity t‖ ≤ c ∧
    t^j*Real.sqrt t*‖l.space.identify.symm (iteratedDeriv j w.velocity t)‖ ≤ c ∧
    t^j*t*‖stokesOperator l.space.identify (iteratedDeriv j w.velocity t)‖ ≤ c := by
  have sp := m.mesh.fractional (a.polygon b m.mesh.exponent l.boundedness) l.scheme m.pressure
  exact (w.flow.pointwise sp.toVelocityEstimates.products
    (projected_budget l.space.mass.subtypeₗᵢ x) j (le_refl _) ht).2

end MixedPath

end CNSAV.Domain
