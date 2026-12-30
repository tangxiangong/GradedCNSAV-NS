import CNSAV.EndpointIdentities
import CNSAV.EndpointEquivalence

/-! The full physical algorithm under the paper's mesh hypotheses, with no temporal threshold for the linear solves. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Paper Paper.Partition
variable {κ β A C M r d α G T R ε : ℝ} {e : Element} {B : Radii Ω}
    {l : Level Ω A e} {K : Velocity Ω →L[ℝ] Velocity Ω} {x : Velocity Ω}
    {g : Schedule T α G} {f : ℝ → Velocity Ω}
variable {N i n j : ℕ} {t : ℕ → ℝ} {U Y : ℕ → l.space.mass} {S : ℕ → ℝ}
    {q : Scalar Ω} {v : Velocity Ω} {a w : l.space.mass} {p b : Scalar Ω}

/-- The exact equations of the endpoint implementation before
introducing any small-step condition. T sets the scalar damping and
is independent of the partition used to test the linear algebra. -/
structure Level.Algorithm (l : Level Ω A e) (T : ℝ) (x : Velocity Ω) : Prop where
  /-- Uniform discrete inf-sup bound for the retained spaces. -/
  stable : Stable l.space.pair A
  /-- One fixed quadratic operator works for every advector. -/
  flux : ∀ v, ∃! q, l.StreamSolve v q
  /-- The mass projection has a unique multiplier. -/
  initial : ∃! p, l.space.pair.Balance 0 (l.projectTo x) 0 (-x) p
  /-- Existence on arbitrary positive intervals, including numerical reference grids. -/
  exists_run : ∀ {N j t}, PositivePartition N j t → ∃ U Y S, l.EndpointScheme N j t T x U Y S
  /-- Exact recovery of the weighted scheme and its converse. -/
  equivalent : ∀ {N j t}, PositivePartition N j t → ∀ U Y S,
    l.EndpointScheme N j t T x U Y S ↔
      WeightedTrajectory N j t 1 (1/T) (l.projectTo x)
        l.space.identify l.convection U Y S
  /-- The full mixed equation, pressure correction and scalar formulas. -/
  identities : ∀ {N j t}, PositivePartition N j t → ∀ U Y S n q a w p b,
    n < N → l.EndpointStep j t T U Y S n q a w p b →
      l.EndpointIdentities j t T U Y S n q a w p b
  /-- All computed values agree in the two formulations. -/
  unique : ∀ {N j t}, PositivePartition N j t → ∀ U Y S U' Y' S',
    l.EndpointScheme N j t T x U Y S → l.EndpointScheme N j t T x U' Y' S' →
    (∀ n ≤ N, U n=U' n ∧ S n=S' n) ∧ ∀ n < N, Y n=Y' n

/-- The original Galerkin construction supplies the mixed inf-sup
bound and all requirements of the endpoint implementation. -/
theorem Level.Analysis.algorithm (m : l.Analysis K r) (ht : 0 < T) (x : Velocity Ω) :
    l.Algorithm T x := by
  have st := m.mesh.mixed.stable
  refine ⟨st,l.unique_stream,Pair.initial_balance st x,fun h => Level.endpoints st ht h x,
    fun h _ _ _ => Level.endpoint_iff st ht h,
    fun h _ _ _ _ _ _ _ _ _ hn s => s.identities st ht h hn,?_⟩
  intro N j t h U Y S U' Y' S' a b
  exact (a.projected ht h).unique (b.projected ht h) zero_le_one (one_div_pos.mpr ht).le

/-- The equations solved on the mesh and the equations of every
predicted run describe precisely the same time sequences. -/
theorem PredictedRun.mixed (z : PredictedRun l g x d) (a : l.Algorithm T x) :
    l.EndpointScheme (g.N+2) (cutoff g.N g.t d) g.t T x z.U z.P z.S :=
  (a.equivalent (g.mask d).1 _ _ _).mpr z.equations

end CNSAV.Domain
