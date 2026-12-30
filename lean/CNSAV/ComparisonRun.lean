import CNSAV.SchurGrowth
import CNSAV.Schedule

/-! Actual trajectories of the unpredicted SAV comparison.
The first-step lower bound is selected after fixing the grid. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {A : ℝ} {x y z : Velocity Ω} {K : Velocity Ω →L[ℝ] Velocity Ω}
open Paper
variable {e : Element} {l : Level Ω A e} {z₁ : Velocity Ω}
    {L : ℕ → Level Ω A e} {i₁ : ℕ}
open StartupLoss
variable {k a C : ℝ} {Z : ℕ → Velocity Ω} {τ α A₀ T : ℝ} {N : ℕ} {t : ℕ → ℝ}
variable {g : Schedule T α A₀} {n m : ℕ}

/-- Velocity and scalar of a computed comparison trajectory on
a particular temporal and spatial mesh. -/
structure Run (l : Level Ω A e) (g : Schedule T α A₀) (x : Velocity Ω) where
  /-- Discrete velocities in the mixed kernel. -/
  U : ℕ → l.space.mass
  /-- Scalar endpoints. -/
  S : ℕ → ℝ
  /-- All the literal comparison equations. -/
  equations : Unpredicted (g.N+2) g.t (1/T) (l.projectTo x) l.space.identify l.convection U S

/-- Existence for arbitrary mesh sizes, independent of each other. -/
theorem run_exists (l : Level Ω A e) (g : Schedule T α A₀) (x : Velocity Ω) :
    Nonempty (Run l g x) := by
  obtain ⟨U,S,h⟩ := unpredicted_exists l.space.identify l.convection (l.projectTo x)
    g.grid.damping.1.le g.grid.inc
  exact ⟨U,S,h⟩

/-- Ambient mass velocities, used to compare different spaces. -/
noncomputable def Run.velocity (b : Run l g x) (n : ℕ) : Velocity Ω := b.U n

/-- The scalar deficit at every positive node, including the
Euler values but excluding the prescribed initial scalar. -/
def Run.deficit (b : Run l g x) :=
  ∀ n, 1 ≤ n → n ≤ g.N+2 → |b.S n| ≤ exactSAV (1/T) T/2

/-- A sufficiently large Schur norm forces the claimed scalar
deficit, uniformly in every index beyond time zero. -/
theorem Run.large (b : Run l g x) (hx : ‖x‖ ≤ exactSAV (1/T) T/4)
    (hs : 16*(1+‖x‖) ≤ (exactSAV (1/T) T)^2*
      (g.t 1*beta (1/T) g.t 0*Real.sqrt (l.schur g.first x))) : b.deficit := by
  intro n hn hn'
  have hc := l.contraction x
  exact b.equations.loss g.grid (l.response_eq g.first x) (Schedule.floor_pos T)
    (Schedule.floor_le _ g.grid.final_pos) (hc.trans hx)
    ((show 16*(1+‖l.projectTo x‖) ≤ 16*(1+‖x‖) by linarith only [hc]).trans hs) hn hn'

/-- For each fixed grid the deficit holds from some spatial
level onward for every solution of the comparison equations. -/
theorem Refinement.deficit (p : Refinement L) (d : TestDense (helm Ω) (core Ω Plane))
    (hd : TraceDensity Ω) (g : Schedule T α A₀) (o : Obstruction x Z (exactSAV (1/T) T)) :
    ∀ᶠ j in atTop, ∀ b : Run (L j) g x, b.deficit := by
  filter_upwards [p.large d hd o g.grid (Schedule.floor_pos T)] with j hj b
  exact b.large o.small.le hj

end CNSAV.Domain
