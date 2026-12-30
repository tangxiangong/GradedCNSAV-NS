import CNSAV.SubstepSolve

/-! Nodal and stage estimates at the same physical midpoints of the unsubdivided grid. -/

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
variable {a H : ℝ} {L : ℕ}

/-- Coefficient for a reference gradient sampled at a true midpoint.
The factor (2L)⁻² retains the improvement from subdivision. -/
noncomputable def sampleCost (a : ℝ) (c : TimeChoice) (L : ℕ) :=
  |c.rates.gradient| *(a/2)^(-(5/2:ℝ))/(2*(L:ℝ))^2

/-- Reference samples as velocity values in the original mass space. -/
noncomputable def Subrun.sample (y : Subrun l g (2*L) x d) (i : ℕ) :=
  y.U (sampleIndex L i)

/-- Weighted nodal accuracy applied to the true middle of the
coarse step. The short-time weight is paid at a/2, independently
of where the observation interval crosses that step. -/
theorem Subrun.accuracy (y : Subrun l g (2*L) x d) (hL : 0 < L)
    (b : l.Algorithm T x) (h : l.RatesAt x f T α H d c ε D)
    (hG : subBound G T α (2*L) ≤ H) (w : MixedPath l x) (small : g.size ≤ c.step)
    (ha : 0 < a) (lo : 1 ≤ i) (hi : i ≤ g.N+2) (ht : a ≤ g.t i) :
    ‖l.space.identify.symm (y.sample i-midAt g.t w.velocity i)‖ ≤
      sampleCost a c L*g.size^2 := by
  have h₂ : 0 < 2*L := by omega
  obtain ⟨hj,hj',he,hk⟩ := g.sample hL lo hi
  have hu := (y.rates h₂ b h hG w small).gradient _ hj
    (hj'.trans_eq (Nat.sub_add_cancel (g.subcount h₂).le).symm)
  rw [he,hk] at hu
  have hn := g.middle_lower hi ht
  have hp := (half_pos ha).trans_le hn
  have hs := g.increment lo hi
  apply hu.trans
  calc
    _ ≤ |c.rates.gradient| *(g.size/(2*(L:ℝ)))^2*(a/2)^(-(5/2:ℝ)) :=
      mul_le_mul (mul_le_mul (le_abs_self _)
        (pow_le_pow_left₀ (div_nonneg hs.1.le (by positivity))
          (div_le_div_of_nonneg_right hs.2 (by positivity)) 2)
        (sq_nonneg _) (abs_nonneg _))
        (Real.rpow_le_rpow_of_nonpos (half_pos ha) hn (by norm_num))
        (Real.rpow_nonneg hp.le _) (by positivity)
    _ = _ := by unfold sampleCost; ring

/-- The stage of the original computation has the same order in
the same observation window, under the common grading bound. -/
theorem PredictedRun.stage_accuracy (z : PredictedRun l g x d)
    (h : l.RatesAt x f T α H d c ε D) (hG : G ≤ H)
    (w : MixedPath l x) (small : g.size ≤ c.step)
    (ha : 0 < a) (lo : 1 ≤ i) (hi : i ≤ g.N+2) (ht : a ≤ g.t i) :
    ‖l.space.identify.symm (stageValue (cutoff g.N g.t d) g.t z.U i-
      midAt g.t w.velocity i)‖ ≤ |c.rates.midpoint| *a^(-(5/2:ℝ))*g.size^2 :=
  g.positive ha lo hi ht (by norm_num)
    ((h.partition (g.grid.enlarge hG) w z.equations small).midpoint i lo hi)

end CNSAV.Domain
