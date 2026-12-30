import CNSAV.MassDominated
import CNSAV.ScaledMass
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! Strong continuity at the identity for plane dilations on vector-valued L². -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X Y : Whole E} {p : Plane → E} {s r : ℕ → ℝ} {c x : Plane}

/-- Fixed compact domination when all dilation factors are at
least one half, first on continuous compact representatives. -/
theorem compact_scale_limit (c : Plane) (hs : ∀ n, 1/2 ≤ s n)
    (ht : Tendsto s atTop (𝓝 1)) (hp : Continuous p)
    (hk : HasCompactSupport p) (he : X =ᵐ[volume] p) :
    Tendsto (fun n => scaleAt c (s n) E X) atTop (𝓝 X) := by
  obtain ⟨R,hR⟩ := hk.isCompact.isBounded.subset_closedBall c
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hp
  have hm : MemLp ((closedBall c (2*R)).indicator (fun _ => C)) 2 volume :=
    memLp_indicator_const _ measurableSet_closedBall _ (Or.inr
      (isCompact_closedBall _ _).measure_lt_top.ne)
  have h₀ (n) : 0 < s n := lt_of_lt_of_le (by norm_num) (hs n)
  refine dominated_mass (a := fun n => p ∘ zoom c (s n))
    (fun n => (scaleAt_ae c (h₀ n) X).trans ((zoom_quasi c (h₀ n)).ae_eq he))
    he hm (Eventually.of_forall ?_) ?_
  · intro n x
    by_cases hx : x ∈ closedBall c (2*R)
    · rw [indicator_of_mem hx]
      exact hC _
    rw [indicator_of_notMem hx,norm_le_zero_iff]
    by_contra hn
    have h := hR (subset_closure (show zoom c (s n) x ∈ Function.support p from hn))
    rw [mem_closedBall,dist_eq_norm,zoom,add_sub_cancel_left,norm_smul,
      Real.norm_of_nonneg (h₀ n).le] at h
    apply hx
    rw [mem_closedBall,dist_eq_norm]
    linarith only [h,mul_le_mul_of_nonneg_right (hs n) (norm_nonneg (x-c))]
  · intro t
    have h : Tendsto (fun n => zoom c (s n) t) atTop (𝓝 t) := by
      simpa [zoom] using tendsto_const_nhds (x := c) |>.add (ht.smul_const (t-c))
    exact (hp.tendsto _).comp h

/-- The mass estimate at any two inputs is uniform in the
approaching sequence of dilation factors. -/
theorem scale_dist (c : Plane) {a : ℝ} (ha : 1/2 ≤ a) (X Y : Whole E) :
    dist (scaleAt c a E X) (scaleAt c a E Y) ≤ 2*dist X Y := by
  have hp : 0 < a := by linarith
  rw [dist_eq_norm,← map_sub,scaleAt_norm c hp,dist_eq_norm]
  exact mul_le_mul_of_nonneg_right (by rw [inv_le_iff_one_le_mul₀ hp]; linarith)
    (norm_nonneg _)

/-- Apply compact density to the actual equivalence class. -/
theorem scale_limit (c : Plane) (hs : ∀ n, 1/2 ≤ s n) (ht : Tendsto s atTop (𝓝 1))
    (X : Whole E) : Tendsto (fun n => scaleAt c (s n) E X) atTop (𝓝 X) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨f,hf,hd,hc,hm⟩ := (Lp.memLp X).exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num) (by positivity : ENNReal.ofReal (ε/5) ≠ 0)
  let Y := hm.toLp f
  have he : dist X Y ≤ ε/5 := by
    rw [Lp.dist_def,eLpNorm_congr_ae (EventuallyEq.sub (.refl _ X) hm.coeFn_toLp)]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hd).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have h := compact_scale_limit c hs ht hc hf hm.coeFn_toLp
  filter_upwards [Metric.tendsto_nhds.mp h _ (show 0 < ε/5 by positivity)] with n hn
  change dist (scaleAt c (s n) E Y) Y < _ at hn
  apply (dist_triangle _ (scaleAt c (s n) E Y) _).trans_lt
  rw [dist_comm X] at he
  linarith only [scale_dist c (hs n) X Y,dist_triangle (scaleAt c (s n) E Y) Y X,
    he,hn,hε,dist_comm X Y]

end CNSAV.Domain
