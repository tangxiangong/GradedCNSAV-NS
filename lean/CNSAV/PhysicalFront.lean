import CNSAV.SharpLoad
import CNSAV.ProjectionOrders
import CNSAV.RunLaws

/-! The original two-coefficient negative-norm estimate for the physical mixed scheme. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Paper Paper.Partition
variable {κ β A C M r d α G T R ε : ℝ} {e : Element} {B : Radii Ω}
    {l : Level Ω A e} {K : Velocity Ω →L[ℝ] Velocity Ω} {x : Velocity Ω}
    {g : Schedule T α G} {f : ℝ → Velocity Ω}
open LocalLoad
variable {a b : ℝ} {n : ℕ}

/-- The dual residual coefficient depends only on the data, the
original grading constants and the physical fractional scale cost L.
The normalized grading constant is common to every schedule. -/
noncomputable def predictedCost (x : Velocity Ω) (T α G L : ℝ) :=
  let H := Paper.Partition.normalize G T α
  let D := Grading.factor H α
  let q := (Grading.ratio H)^2
  residualCost L ((4+D^2)*(q^3*Flow.pointCap 2 L (‖x‖^2)))
    (1+D^2*q^α) (prefixConstant x G T α*T^2) (‖x‖^2)

/-- Literal estimate in the negative norm, before any comparison or
small-step argument. The two physical supremum norms are those of the
RT extrapolation and the Galerkin average, respectively. -/
def Level.PredictedLoad (l : Level Ω A e) (x : Velocity Ω) (T α G d L : ℝ) : Prop :=
  let C := predictedCost x T α G L
  1 ≤ C ∧ ∀ (g : Schedule T α G) (z : PredictedRun l g x d) (w : MixedPath l x),
    ∀ n, 2 ≤ n → n < cutoff g.N g.t d →
    let j := cutoff g.N g.t d
    let E := err z.U (w.velocity ∘ g.t)
    let W := stageValue j g.t E (n+1)
    let Y := history g.t z.U n
    let V := meanAt g.t w.velocity n
    let k := normAt 0 (l.flux Y)+normAt 0 (V : Velocity Ω)
    let q := (relStep g.t n)^2
    negativeNorm l.space.identify (linearLoad l.space.identify j g.t E n) ≤
      C*k*(‖W‖+‖E n‖+‖E (n-1)‖+q)+C*q/Real.sqrt (g.t (n+1))

/-- Put the scalar error in relative-step units using only the fixed
terminal time. This includes both backward Euler intervals. -/
theorem PredictedRun.relative_deviation (z : PredictedRun l g x d) (hn : n < cutoff g.N g.t d) :
    0 ≤ prefixConstant x G T α*T^2 ∧
    |SAV.deviation (1/T) g.t z.S n| ≤ prefixConstant x G T α*T^2*(relStep g.t n)^2 := by
  have hc : 0 ≤ prefixConstant x G T α := by unfold prefixConstant SAV.cap; positivity
  have hi := hn.trans_le z.equations.last
  have ht := g.grid.grading.time_pos (by omega : 1 ≤ n+1) hi
  have hm := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le (g.top hi) 2)
    (sq_nonneg (relStep g.t n))
  rw [← mul_pow, relStep, mul_div_cancel₀ _ ht.ne'] at hm
  refine ⟨mul_nonneg hc (sq_nonneg _),?_⟩
  rw [mul_assoc]
  exact ((le_add_of_nonneg_left (abs_nonneg _)).trans (z.scalar_prefix hn)).trans
    (mul_le_mul_of_nonneg_left hm hc)

/-- Use the two endpoint estimates with their original factors and
the physical Oseen equations to prove the full predicted load bound. -/
theorem Level.FractionalBounds.predicted (h : l.FractionalBounds K r a b) :
    l.PredictedLoad x T α G d (meshCost r a b) := by
  refine ⟨(le_max_left _ _).trans (le_max_left _ _),?_⟩
  intro g z w n lo hn j E W Y V k q
  obtain ⟨hQ,hχ⟩ := z.relative_deviation hn
  exact sharp_load g.grid.grading.grid z.equations (projected_budget l.space.mass.subtypeₗᵢ x)
    g.grid.damping.1.le w.flow h.scale.toVelocityEstimates lo hn hQ hχ
    (normAt_nonneg 0 (l.flux Y)) (normAt_nonneg 0 (V : Velocity Ω))
    (fun v => (h.endpoints Y v).trans (min_le_right _ _))
    (fun v => (h.endpoints v V).trans (min_le_left _ _))

end CNSAV.Domain
