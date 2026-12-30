import CNSAV.PositiveLimit

/-! Uniform convergence of the predicted scalar on positive indices including both backward Euler values. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Paper Paper.Partition
variable {κ β A C M r d α G T R ε : ℝ} {e : Element} {B : Radii Ω}
    {l : Level Ω A e} {K : Velocity Ω →L[ℝ] Velocity Ω} {x : Velocity Ω}
    {g : Schedule T α G} {f : ℝ → Velocity Ω}
variable {c : TimeChoice} {D : ℝ}
    {i m : ℕ}
variable {a b : ℝ} {L : ℕ → Level Ω A e} {grids : ℕ → Schedule T α G}

/-- Absolute scalar error at every positive index bounded by the
actual maximum step with one constant at all mesh levels. -/
theorem Level.RatesAt.scalar_uniform (h : l.RatesAt x f T α G d c ε D)
    (w : MixedPath l x) (z : PredictedRun l g x d) (small : g.size ≤ c.step)
    (hm : 1 ≤ m) (hm' : m ≤ g.N+2) :
    |z.S m-exactSAV (1/T) (g.t m)| ≤ |c.rates.scalar| *g.size^2 := by
  obtain ⟨hp,hk⟩ := g.increment hm hm'
  exact ((h.fully g w z small).scalar m hm hm').trans (mul_le_mul (le_abs_self _)
    (pow_le_pow_left₀ hp.le hk _) (sq_nonneg _) (abs_nonneg _))

/-- Uniform refinement statement, without a spatial refinement
requirement. The selected node may vary arbitrarily with the grid. -/
theorem predicted_scalar_limit (r : ∀ j, (L j).RatesAt x f T α G d c ε D)
    (w : ∀ j, MixedPath (L j) x) (z : ∀ j, PredictedRun (L j) (grids j) x d)
    (ht : Tendsto (fun j => (grids j).size) atTop (𝓝 0))
    (i : ℕ → ℕ) (hi : ∀ j, 1 ≤ i j ∧ i j ≤ (grids j).N+2) :
    Tendsto (fun j => (z j).S (i j)-exactSAV (1/T) ((grids j).t (i j))) atTop (𝓝 0) := by
  have h := (ht.pow 2).const_mul |c.rates.scalar|
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at h
  refine squeeze_zero_norm' ?_ h
  filter_upwards [ht.eventually (gt_mem_nhds c.positive)] with j hj
  rw [Real.norm_eq_abs]
  exact (r j).scalar_uniform (w j) (z j) hj.le (hi j).1 (hi j).2

/-- The terminal node is exactly T on every scheduled grid. -/
theorem predicted_terminal_limit (r : ∀ j, (L j).RatesAt x f T α G d c ε D)
    (w : ∀ j, MixedPath (L j) x) (z : ∀ j, PredictedRun (L j) (grids j) x d)
    (ht : Tendsto (fun j => (grids j).size) atTop (𝓝 0)) :
    Tendsto (fun j => (z j).S ((grids j).N+2)) atTop (𝓝 (exactSAV (1/T) T)) := by
  have hi (j : ℕ) : 1 ≤ (grids j).N+2 := by omega
  have h := predicted_scalar_limit r w z ht (fun j => (grids j).N+2) (fun j => ⟨hi j,le_rfl⟩)
  simp only [fun j => (grids j).grid.final] at h
  simpa only [sub_add_cancel,zero_add] using h.add_const (exactSAV (1/T) T)

end CNSAV.Domain
