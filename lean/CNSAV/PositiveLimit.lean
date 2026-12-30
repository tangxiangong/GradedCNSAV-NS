import CNSAV.PositiveRates

/-! Vanishing maximum error on every positive interval along independently refining grids. -/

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

/-- Maximum nodal velocity error in the same physical norm and
with the same empty-window convention as for the comparison method. -/
noncomputable def PredictedRun.maxError (z : PredictedRun l g x d)
    (f : ℝ → Velocity Ω) (a b : ℝ) :=
  (Finset.range (g.N+2)).sup' ⟨0,Finset.mem_range.mpr (by omega)⟩
    (fun i => if g.t (i+1) ∈ Icc a b then ‖(z.U (i+1) : Velocity Ω)-f (g.t (i+1))‖ else 0)

/-- Nonnegativity includes the case of an empty window. -/
theorem PredictedRun.max_nonneg (z : PredictedRun l g x d) (f : ℝ → Velocity Ω) (a b : ℝ) :
    0 ≤ z.maxError f a b := by
  unfold maxError
  apply le_trans _ (Finset.le_sup' _ (Finset.mem_range.mpr (by omega : 0 < g.N+2)))
  split <;> simp

/-- The total pointwise comparison bounds the maximum without
requiring the physical endpoints to be mesh nodes. -/
theorem Level.RatesAt.maximum_total (h : l.RatesAt x f T α G d c ε D)
    (w : MixedPath l x) (z : PredictedRun l g x d) (small : g.size ≤ c.step)
    (he : ε < 1/2) (ha : 0 < a) (b : ℝ) :
    z.maxError f a b ≤ |D| *a^(-1+ε)*l.size^(2-2*ε)+|c.rates.mass| *a^(-(2:ℝ))*g.size^2 := by
  have hs := (l.triangulation.shape l.triangulation.largest.choose).pos
  apply Finset.sup'_le
  intro i hi
  split
  · next ht => exact h.positive_total w z small he ha (by omega) (Finset.mem_range.mp hi) ht.1
  · positivity

/-- Any two sequences tending to zero suffice. The initial mass
vector, loss exponent, coefficient and threshold are all fixed. -/
theorem positive_limit (r : ∀ j, (L j).RatesAt x f T α G d c ε D)
    (w : ∀ j, MixedPath (L j) x) (z : ∀ j, PredictedRun (L j) (grids j) x d)
    (he : ε < 1/2) (ha : 0 < a) (b : ℝ)
    (hs : Tendsto (fun j => (L j).size) atTop (𝓝 0))
    (ht : Tendsto (fun j => (grids j).size) atTop (𝓝 0)) :
    Tendsto (fun j => (z j).maxError f a b) atTop (𝓝 0) := by
  have hp : 0 < 2-2*ε := by linarith
  have h := ((hs.rpow_const (p := 2-2*ε) (Or.inr hp.le)).const_mul (|D| *a^(-1+ε))).add
    ((ht.pow 2).const_mul (|c.rates.mass| *a^(-(2:ℝ))))
  rw [Real.zero_rpow hp.ne',zero_pow (by decide : 2 ≠ 0),mul_zero,mul_zero,add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun j => (z j).max_nonneg f a b) ?_
  filter_upwards [ht.eventually (gt_mem_nhds c.positive)] with j hj
  exact (r j).maximum_total (w j) (z j) hj.le he ha b

end CNSAV.Domain
