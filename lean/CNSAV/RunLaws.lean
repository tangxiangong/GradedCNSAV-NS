import CNSAV.PredictedRun
import CNSAV.ScheduleCost
import CNSAV.LinearResolution

/-! Exact laws before any time-step restriction, for both the physical Galerkin curve and the predicted trajectory. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Paper Paper.Partition
variable {κ β A C M r d α G T R ε : ℝ} {e : Element} {B : Radii Ω}
    {l : Level Ω A e} {K : Velocity Ω →L[ℝ] Velocity Ω} {x : Velocity Ω}
    {g : Schedule T α G} {f : ℝ → Velocity Ω}

/-- The exponential equations, integral kinetic energy and time
averages for the very same velocity as in the mixed equations. -/
structure MixedPath.Laws (w : MixedPath l x) (T : ℝ) : Prop where
  /-- Initial projected velocity and unit scalar. -/
  initial : w.velocity 0=l.projectTo x ∧ exactSAV (1/T) 0=1
  /-- Both equations with the original exponential factor. -/
  exponential : ∀ t : ℝ, HasDerivAt w.velocity
      (-stokesOperator l.space.identify (w.velocity t)-
        (Real.exp ((1/T)*t)*exactSAV (1/T) t) • l.convection (w.velocity t) (w.velocity t)) t ∧
    HasDerivAt (exactSAV (1/T)) (Real.exp ((1/T)*t)*
      ⟪l.convection (w.velocity t) (w.velocity t),w.velocity t⟫-(1/T)*exactSAV (1/T) t) t
  /-- Energy identity with the weak gradient over the polygon. -/
  kinetic : ∀ s : ℝ, ‖w.velocity s‖^2+
    2*(∫ t in (0:ℝ)..s, ‖grad Ω (w.velocity t : Velocity Ω)‖^2)=‖l.projectTo x‖^2
  /-- Integrated velocity equation for arbitrary increasing consecutive nodes. -/
  average : ∀ (t : ℕ → ℝ) (n : ℕ), t n < t (n+1) →
    Integrated l.space.identify t (w.velocity ∘ t) (meanAt t w.velocity)
      (meanAt t (fun s => l.convection (w.velocity s) (w.velocity s))) n

/-- Project the mixed motion and integrate the resulting Galerkin ODE. -/
theorem MixedPath.laws (w : MixedPath l x) (T : ℝ) : w.Laws T := by
  refine ⟨⟨w.flow.initial,by simp [exactSAV]⟩,w.exponential _,?_,
    fun _ _ hn => w.flow.integrated hn⟩
  intro s
  have he (v : l.space.mass) : ‖grad Ω (v : Velocity Ω)‖=‖l.space.identify.symm v‖ :=
    l.space.pair.gradient v
  simp only [he]
  exact w.flow.energy s

/-- The prefix scalar error coefficient uses the unprojected initial
mass and the constants of the original grading. -/
noncomputable def prefixConstant (x : Velocity Ω) (G T α : ℝ) :=
  (1+Real.exp 1)*(SAV.cap x+4)*((Grading.factor (Partition.normalize G T α) α)^2*(1/T))^2+(1/T)^2

/-- The exact scalar and convection coefficient errors throughout
prediction, with a constant uniform in the triangulation and schedule. -/
theorem PredictedRun.scalar_prefix (z : PredictedRun l g x d) {n : ℕ} (hn : n < cutoff g.N g.t d) :
    |SAV.error (1/T) g.t z.S (n+1)|+|SAV.deviation (1/T) g.t z.S n| ≤
      prefixConstant x G T α*(g.t (n+1)-g.t n)^2 := by
  have h := scalar_early g.grid.grading.grid z.equations g.grid.damping.1.le
    g.grid.damping.2.le hn
  have hc : SAV.cap (l.projectTo x) ≤ SAV.cap x := by
    unfold SAV.cap
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add (projected_budget l.space.mass.subtypeₗᵢ x) le_rfl) (sq_nonneg _))
  have h₁ := mul_le_mul_of_nonneg_left (add_le_add_right hc 4)
    (show 0 ≤ 1+Real.exp 1 by positivity)
  have h₂ := mul_le_mul_of_nonneg_right h₁
    (sq_nonneg ((Grading.factor (Partition.normalize G T α) α)^2*(1/T)))
  exact h.trans (mul_le_mul_of_nonneg_right (add_le_add h₂ (le_refl ((1/T)^2)))
    (sq_nonneg (g.t (n+1)-g.t n)))

/-- Well-posedness, linear solution formulas and stability for the
sequence at the actual cutoff. No small-step assumption occurs. -/
structure PredictedRun.Laws (z : PredictedRun l g x d) : Prop where
  /-- Agreement on the entire computed range. -/
  unique : ∀ y : PredictedRun l g x d,
    (∀ n ≤ g.N+2, z.U n=y.U n ∧ z.S n=y.S n) ∧ ∀ n < g.N+2, z.P n=y.P n
  /-- The actual switch and the number of linear solves. -/
  work : g.Work d
  /-- Velocity and scalar weights, including the double extrapolation. -/
  weights : ∀ n < g.N+2, let j := cutoff g.N g.t d
    (n < 2 → velocityWeight j g.t n=1 ∧ savWeight n=1) ∧
    (2 ≤ n → savWeight n=1/2 ∧
      (n < j → velocityWeight j g.t n=g.t (n+1)/(g.t (n+1)+g.t n))) ∧
    (j ≤ n → velocityWeight j g.t n=1/2 ∧
      convectionLoad l.convection g.t z.U z.P n=
        l.convection (history g.t z.U n) (history g.t z.U n))
  /-- Invertibility, Schur formulas and both jump terms at each step. -/
  resolution : ∀ n < g.N+2, LinearResolution (cutoff g.N g.t d) g.t 1 (1/T)
    l.space.identify l.convection z.U z.P z.S n
  /-- Cumulative dissipation with the initial mass on the right. -/
  energy : ∀ n ≤ g.N+2,
    ‖z.U n‖^2+(z.S n)^2+2*∑ i ∈ Finset.range n, (g.t (i+1)-g.t i)*
      (‖l.space.identify.symm (stage (velocityWeight (cutoff g.N g.t d) g.t i)
        (z.U (i+1)) (z.U i))‖^2+
        (1/T)*(scalarStage (savWeight i) (z.S (i+1)) (z.S i))^2) ≤ ‖x‖^2+1
  /-- The scalar estimate needs no time-step restriction on the prefix. -/
  scalar : ∀ n < cutoff g.N g.t d,
    |SAV.error (1/T) g.t z.S (n+1)|+|SAV.deviation (1/T) g.t z.S n| ≤
      prefixConstant x G T α*(g.t (n+1)-g.t n)^2

/-- Assemble all step laws from the projected physical equations. -/
theorem PredictedRun.laws (z : PredictedRun l g x d) (hd : d < T) : z.Laws :=
  ⟨z.unique,g.work hd,fun _ => z.weights,
    fun _ => z.equations.resolution zero_le_one g.grid.damping.1.le,
    fun _ => z.energy,fun _ => z.scalar_prefix⟩

end CNSAV.Domain
