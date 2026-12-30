import CNSAV.MixedEqualWeight
import CNSAV.UnpredictedUnique
import CNSAV.EndpointScheme
import CNSAV.ComparisonRun

/-! Equivalence between the unpredicted kernel equations and actual mixed solves on every grid. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Paper Paper.Partition
variable {κ β A C M r d α G T R ε : ℝ} {e : Element} {B : Radii Ω}
    {l : Level Ω A e} {K : Velocity Ω →L[ℝ] Velocity Ω} {x : Velocity Ω}
    {g : Schedule T α G} {f : ℝ → Velocity Ω}
open StartupLoss
variable {U U' : ℕ → l.space.mass} {S S' : ℕ → ℝ} {n : ℕ}

/-- One physical comparison step with the exact stream and pressure
variables. The same history enters both convection slots and the same
Euler or CN weight enters both the scalar and velocity equations. -/
def Level.UnpredictedStep (l : Level Ω A e) (g : Schedule T α G)
    (U : ℕ → l.space.mass) (S : ℕ → ℝ) (n : ℕ) (q p : Scalar Ω) : Prop :=
  let y := history g.t U n
  let k := g.t (n+1)-g.t n
  let θ := savWeight n
  let β := beta (1/T) g.t n
  let Q := stage θ (U (n+1)) (U n)
  let z := scalarStage θ (S (n+1)) (S n)
  let F := l.transport q y
  l.StreamSolve y q ∧
    l.space.pair.Balance k (U (n+1)-U n) Q ((k*β*z) • F) (k • p) ∧
    S (n+1)-S n+k*(1/T)*z=k*β*⟪F,(Q : Velocity Ω)⟫

/-- The unpredicted method on the full velocity and pressure spaces
for a fixed datum x. The initial condition uses the mixed mass solve. -/
structure Level.UnpredictedScheme (l : Level Ω A e) (g : Schedule T α G)
    (x : Velocity Ω) (U : ℕ → l.space.mass) (S : ℕ → ℝ) : Prop where
  /-- The L² mass projection of the fixed velocity. -/
  initial : ∃ p, l.space.pair.Balance 0 (U 0) 0 (-x) p
  /-- Initial value of the exponential scalar. -/
  scalar : S 0=1
  /-- Poisson solve and coupled momentum and scalar equations at every step. -/
  advance : ∀ n < g.N+2, ∃ q p, l.UnpredictedStep g U S n q p

/-- The stream equation projects the unpredicted full load to the
identical history in both slots, also at the two starting values. -/
theorem Level.unpredicted_step_iff (hn : n < g.N+2) :
    (∃ q p, l.UnpredictedStep g U S n q p) ↔
      Step (savWeight n) (savWeight n) (g.t (n+1)-g.t n) 1 (1/T) (beta (1/T) g.t n)
        (stokesOperator l.space.identify).toLinearMap
        (l.convection (history g.t U n) (history g.t U n))
        (U (n+1)) (U n) (S (n+1)) (S n) := by
  let y := history g.t U n
  let lift := fun (q : Scalar Ω) =>
    l.space.pair.equal_weight_step (θ := savWeight n) (γ := 1/T) (β := beta (1/T) g.t n)
      (f := l.transport q y) (v := U (n+1)) (u := U n) (s := S (n+1)) (s₀ := S n)
      (sub_pos.mpr (g.grid.inc n hn))
  have identify (q : Scalar Ω) (hq : l.StreamSolve y q) :
      project l.space.mass.subtypeₗᵢ (l.transport q y)=l.convection y y :=
    Level.StreamSolve.project (l := l) (u := y) hq y
  constructor
  · rintro ⟨q,p,step⟩
    have h := lift q
    rw [identify q step.1] at h
    exact h.mpr ⟨p,step.2⟩
  · intro z
    obtain ⟨q,hq⟩ := (l.unique_stream y).exists
    have h := lift q
    rw [identify q hq] at h
    obtain ⟨p,hp⟩ := h.mp z
    exact ⟨q,p,hq,hp⟩

/-- Equivalence of the physical mixed scheme and the comparison run
used in the first-step obstruction. The step has no predictor even on
the two backward Euler intervals. -/
theorem Level.unpredicted_iff :
    l.UnpredictedScheme g x U S ↔
      Unpredicted (g.N+2) g.t (1/T) (l.projectTo x) l.space.identify l.convection U S := by
  constructor
  · intro z
    refine ⟨?_,z.scalar,?_⟩
    · exact l.space.pair.mass_iff.mp z.initial
    · exact fun i hi => (Level.unpredicted_step_iff (l := l) (g := g) (U := U) (S := S) hi).mp
        (z.advance i hi)
  · intro z
    exact ⟨l.space.pair.mass_iff.mpr z.initial,z.scalar,
      fun i hi => (Level.unpredicted_step_iff (l := l) (g := g) (U := U) (S := S) hi).mpr
        (z.step i hi)⟩

/-- Every array satisfying the full mixed equations determines a
comparison trajectory with those exact nodal values. -/
def Level.UnpredictedScheme.run (z : l.UnpredictedScheme g x U S) : Run l g x :=
  ⟨U,S,Level.unpredicted_iff.mp z⟩

/-- Every comparison trajectory admits the mixed pressure and the
stream reconstruction at each step. -/
theorem Run.mixed (z : Run l g x) : l.UnpredictedScheme g x z.U z.S :=
  Level.unpredicted_iff.mpr z.equations

end CNSAV.Domain
