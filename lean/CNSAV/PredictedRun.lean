import CNSAV.MixedPath
import CNSAV.CommonThreshold
import CNSAV.JointDissipation

/-! Well-posedness and exact choices of weights on a physical mesh, including both Euler starts. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Paper Paper.Partition
variable {κ β A C M r d α G T R ε : ℝ} {e : Element} {B : Radii Ω}
    {l : Level Ω A e} {K : Velocity Ω →L[ℝ] Velocity Ω} {x : Velocity Ω}
    {g : Schedule T α G} {f : ℝ → Velocity Ω}

/-- Computed endpoints, predictors and scalars, with no imposed
bounds and with the physical cutoff calculated from the time nodes. -/
structure PredictedRun (l : Level Ω A e) (g : Schedule T α G) (x : Velocity Ω) (d : ℝ) where
  /-- The nodal velocities. -/
  U : ℕ → l.space.mass
  /-- The Oseen predictor or the second extrapolated factor. -/
  P : ℕ → l.space.mass
  /-- The nodal scalar. -/
  S : ℕ → ℝ
  /-- The projected initial condition and all discrete equations. -/
  equations : WeightedTrajectory (g.N+2) (cutoff g.N g.t d) g.t 1 (1/T) (l.projectTo x)
    l.space.identify l.convection U P S

/-- Existence for every allowed mesh and any cutoff below the
terminal time, with no step bound. -/
theorem Level.predicted_exists (l : Level Ω A e) (g : Schedule T α G) (x : Velocity Ω)
    (hd : d < T) : Nonempty (PredictedRun l g x d) := by
  obtain ⟨U,P,S,z⟩ := g.grid.trajectory l.space.identify l.convection l.skew (l.projectTo x) hd
  exact ⟨U,P,S,z⟩

namespace PredictedRun
variable (z : PredictedRun l g x d) {n : ℕ}
include z

/-- Uniqueness on the computed intervals, with no requirement on
arbitrary extensions of a finite array. -/
theorem unique (y : PredictedRun l g x d) :
    (∀ n ≤ g.N+2, z.U n=y.U n ∧ z.S n=y.S n) ∧ ∀ n < g.N+2, z.P n=y.P n :=
  z.equations.unique y.equations zero_le_one g.grid.damping.1.le

/-- The first two steps have two backward Euler weights. On the
remaining predicted interval the velocity is time weighted. The
scalar has the CN weight on every step after the two starts. -/
theorem weights (hn : n < g.N+2) :
    let j := cutoff g.N g.t d
    (n < 2 → velocityWeight j g.t n=1 ∧ savWeight n=1) ∧
    (2 ≤ n → savWeight n=1/2 ∧
      (n < j → velocityWeight j g.t n=g.t (n+1)/(g.t (n+1)+g.t n))) ∧
    (j ≤ n → velocityWeight j g.t n=1/2 ∧
      convectionLoad l.convection g.t z.U z.P n=
        l.convection (history g.t z.U n) (history g.t z.U n)) := by
  intro j
  have hj : 2 ≤ j := z.equations.starts
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  · simp [velocityWeight,weightedTheta,savWeight,h,h.trans_le hj]
  · exact ⟨if_neg (not_lt.mpr h),fun hj' => by
      simp [velocityWeight,weightedTheta,not_lt.mpr h,hj']⟩
  · simp [velocityWeight,not_lt.mpr h,convectionLoad,z.equations.extrapolate n h hn]

/-- The joint dissipation of velocity and scalar is controlled by
the unprojected fixed velocity and the unit scalar. -/
theorem energy (hn : n ≤ g.N+2) :
    ‖z.U n‖^2+(z.S n)^2+2*∑ i ∈ Finset.range n, (g.t (i+1)-g.t i)*
      (‖l.space.identify.symm (stage (velocityWeight (cutoff g.N g.t d) g.t i)
        (z.U (i+1)) (z.U i))‖^2+
        (1/T)*(scalarStage (savWeight i) (z.S (i+1)) (z.S i))^2) ≤ ‖x‖^2+1 := by
  have h := (z.equations.dissipation hn).trans
    (add_le_add_right (projected_budget l.space.mass.subtypeₗᵢ x) 1)
  simpa only [one_mul] using h

end PredictedRun

end CNSAV.Domain
