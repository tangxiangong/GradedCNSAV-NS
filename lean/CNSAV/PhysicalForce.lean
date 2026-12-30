import CNSAV.SharpForce
import CNSAV.ProjectionOrders
import CNSAV.PhysicalSmoothing
import CNSAV.PredictedRun

/-! The weighted old-velocity and nonlinear estimates at all fractional orders. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Paper Paper.Partition
variable {κ β A C M r d α G T R ε : ℝ} {e : Element} {B : Radii Ω}
    {l : Level Ω A e} {K : Velocity Ω →L[ℝ] Velocity Ω} {x : Velocity Ω}
    {g : Schedule T α G} {f : ℝ → Velocity Ω}
open Scale DiscreteInitial
variable {a b : ℝ}

/-- The constants in the squared history and force estimates use
only the original grading, the fractional scale and the initial mass. -/
noncomputable def oldVelocityCost (x : Velocity Ω) (T α G p L : ℝ) :=
  let H := Paper.Partition.normalize G T α
  let a := (Grading.ratio H)^2
  4*(1+(Grading.factor H α)^2*a^α)^2*a*strongCost L (‖x‖^2) p

/-- Physical old-velocity and high-force estimates for the actual
predicted part. The previous maximum never includes the initial
value. Both lines of the nonlinear inequality retain the original
powers, and the first uses only the conforming supremum and gradient. -/
def Level.Nonlinear (l : Level Ω A e) (x : Velocity Ω) (T α G d r L : ℝ) : Prop :=
  let p := 1+r
  let A₀ := oldVelocityCost x T α G p L
  let a := (Grading.ratio (Paper.Partition.normalize G T α))^2
  let C := productFactor L (‖x‖^2)
  let J := l.space.identify
  let D := fractional J 0 r
  let H := fractional J 1 r
  ∀ (g : Schedule T α G) (z : PredictedRun l g x d) (n : ℕ) (lo : 1 ≤ n),
    n < cutoff g.N g.t d →
    let j := cutoff g.N g.t d
    let M := highEnergy H p j g.t z.U
    let δ := oldMaximum M n lo
    let k := g.t (n+1)-g.t n
    let Y := history g.t z.U n
    let Q := stageValue j g.t z.U (n+1)
    let F := linearLoad J j g.t z.U n
    let y := normAt 0 (Y : Velocity Ω)+‖grad Ω (Y : Velocity Ω)‖
    g.t (n+1)*(normAt 0 (Y : Velocity Ω)+normAt 0 (l.flux Y)+‖grad Ω (Y : Velocity Ω)‖)^2 ≤
      A₀*δ^(1/p) ∧
    (2 ≤ n → ∃ v : l.space.mass, stokesShift J 1 (velocityWeight j g.t n*k) v=z.U n ∧
      F= -(l.convection Y Q+SAV.deviation (1/T) g.t z.S n • l.convection Y v) ∧
      k*g.t (n+1)^p*‖D F‖^2 ≤ C*k*g.t (n+1)^p*y^2*(‖H Q‖^2+‖H v‖^2) ∧
      C*k*g.t (n+1)^p*y^2*(‖H Q‖^2+‖H v‖^2) ≤
        3*C*a^p*A₀*relStep g.t n*δ^(1/p)*(M (n+1)+M n))

/-- The projected high product estimate supplies the conforming factor
in the first inequality for every fractional order at once. -/
theorem Level.FractionalBounds.nonlinear (h : l.FractionalBounds K r a b) :
    l.Nonlinear x T α G d r (meshCost r a b) := by
  intro g z n lo hn j M δ k Y Q F y
  have init := projected_budget l.space.mass.subtypeₗᵢ x
  have damp := g.grid.damping
  have hy : 0 ≤ y := add_nonneg (normAt_nonneg _ _) (norm_nonneg _)
  have hy' : y ≤ l.joint Y := by
    rw [l.joint_eq]
    exact add_le_add (le_add_of_nonneg_right (normAt_nonneg _ _)) le_rfl
  have hp : productCost r a b ≤ meshCost r a b :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))
  refine ⟨?_,?_⟩
  · rw [← l.joint_eq Y]
    exact maximum_history g.grid.grading.grid z.equations init damp.1.le h.scale
      g.grid.regular lo hn
  · intro hi
    exact sharp_force g.grid.grading.grid z.equations init damp.1.le damp.2.le h.scale
      g.grid.regular hi hn hy hy' (fun v => (h.mixed Y v).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp hy) (norm_nonneg _)))

end CNSAV.Domain
