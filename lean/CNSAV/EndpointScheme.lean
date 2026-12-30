import CNSAV.EndpointProjection
import CNSAV.PositivePartition
import CNSAV.ProjectionPoisson
import CNSAV.PredictedRun

/-! The direct endpoint algorithm on a given physical level, with a quadratic Poisson solve for the advector. -/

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

/-- Scalar stiffness equation for the RT projection of an ambient field. -/
def Level.StreamSolve (l : Level Ω A e) (v : Velocity Ω) (q : Scalar Ω) :=
  QuadraticStream l.triangulation q ∧ ∀ r, QuadraticStream l.triangulation r →
    ⟪gradQ Ω q,gradQ Ω r⟫=⟪v,rotation Ω (gradQ Ω r)⟫

/-- The single scalar matrix has a unique solution for every right-hand side. -/
theorem Level.unique_stream (l : Level Ω A e) (v : Velocity Ω) : ∃! q, l.StreamSolve v q := by
  obtain ⟨q,hq,_,hu⟩ := projection_poisson l.rt v
  exact ⟨q,hq,fun r hr => hu r hr.1 hr.2⟩

/-- Every solution gives the specified orthogonal RT projection. -/
theorem Level.StreamSolve.flux (h : l.StreamSolve v q) :
    rotation Ω (gradQ Ω q)=l.flux v := by
  obtain ⟨r,_,hr,hu⟩ := projection_poisson l.rt v
  rw [hu q h.1 h.2,hr]

/-- The unprojected convection used in the tests with both velocity
and pressure present. Only the transported factor depends on the
prediction solve. -/
noncomputable def Level.transport (l : Level Ω A e) (q : Scalar Ω) (v : l.space.mass) :=
  advect Ω (rotation Ω (gradQ Ω q)) v

/-- On a discrete solenoidal test the load is exactly the discrete
bilinear field in the evolution equation. -/
theorem Level.StreamSolve.project {u : l.space.mass} (h : l.StreamSolve u q)
    (v : l.space.mass) :
    l.projectTo (l.transport q v)=l.convection u v := by
  rw [Level.transport,h.flux]
  exact l.scheme.load u v

/-- The antisymmetrized integral used for assembly agrees with the
full advection integral, including tests outside the pressure kernel. -/
theorem Level.StreamSolve.skew (h : l.StreamSolve v q) (y : l.space.mass)
    (z : Velocity Ω) (hz : z ∈ l.space.pair.vel) :
    (⟪l.transport q y,z⟫-⟪advect Ω (rotation Ω (gradQ Ω q)) z,y⟫)/2=⟪l.transport q y,z⟫ := by
  have he := Domain.skew (trace_density Ω) _ (l.scheme.flux.bounded v)
    (l.rt.solenoidal v) _ (l.space.pair.conforming y) z (l.space.pair.dir hz)
  change ⟪advect Ω (l.flux v) y,z⟫= -⟪advect Ω (l.flux v) z,(y : Velocity Ω)⟫ at he
  rw [Level.transport,h.flux]
  linarith only [he]

/-- One endpoint solve with the actual exponential evaluation time,
separate averaging parameters and the mixed velocity test space. -/
def Level.EndpointStep (l : Level Ω A e) (j : ℕ) (t : ℕ → ℝ) (T : ℝ)
    (U Y : ℕ → l.space.mass) (S : ℕ → ℝ) (n : ℕ)
    (q : Scalar Ω) (a w : l.space.mass) (p b : Scalar Ω) :=
  let k := t (n+1)-t n
  l.StreamSolve (history t U n : l.space.mass) q ∧
    l.space.pair.EndpointSolve (velocityWeight j t n) k (savWeight n*k)
      (1/T) (beta (1/T) t n) (U n) (U (n+1)) (Y n) (l.transport q (Y n))
      (S n) (scalarStage (savWeight n) (S (n+1)) (S n)) (n < j) a w p b

/-- Mixed system solved for the actual endpoint unknowns. All
velocity unknowns are in the pressure kernel by construction. The
stiffness and load equations are tested on the full velocity space. -/
structure Level.EndpointScheme (l : Level Ω A e) (N j : ℕ) (t : ℕ → ℝ) (T : ℝ)
    (x : Velocity Ω) (U Y : ℕ → l.space.mass) (S : ℕ → ℝ) : Prop where
  /-- Mixed mass projection of the fixed initial datum. -/
  initial : ∃ p, l.space.pair.Balance 0 (U 0) 0 (-x) p
  /-- Unit initial scalar. -/
  scalar : S 0=1
  /-- Restore double extrapolation exactly at the switch. -/
  tail : ∀ n, j ≤ n → n < N → Y n=history t U n
  /-- A scalar Poisson solve and the two mixed responses on every interval. -/
  advance : ∀ n < N, ∃ q a w p b, l.EndpointStep j t T U Y S n q a w p b

end CNSAV.Domain
