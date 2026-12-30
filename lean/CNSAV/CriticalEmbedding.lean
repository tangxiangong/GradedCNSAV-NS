import CNSAV.CriticalCutoff
import CNSAV.EventuallyBoundedIntegral

/-! Critical Sobolev embedding on domains with a uniform area bound on small balls. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace Critical
variable {r p c d a b S D M : ℝ} {μ : Measure Plane}
    {x y : Plane} {E : Type*} [NormedAddCommGroup E] {f : Plane → E} {n : ℕ}
variable [NormedSpace ℝ E] [SFinite μ] {v : Lp E 2 μ}

/-- Critical Lebesgue integrability, obtained by removing the height
cutoff after integration, without any smooth approximation hypothesis. -/
theorem power_integral (hr : r ∈ Ioo (0:ℝ) 1) (hd : Density μ c)
    (hv : v ∈ (fractionalClass E μ r).space) :
    Integrable (fun x => ‖v x‖^power r) μ ∧
    (∫ x, ‖v x‖^power r ∂μ) ≤ (cost r c*(fractionalClass E μ r).size v)^power r := by
  have hc : 0 ≤ cost r c := Real.sqrt_nonneg _
  have hm := (fractionalClass E μ r).nonneg v
  refine eventual_integral_bound (F := fun n x => clip v n x ^ power r)
    (by positivity) (((Lp.stronglyMeasurable v).norm.measurable.pow_const _).aestronglyMeasurable)
    (fun _ => by positivity) (clip_integrable hr (Lp.memLp v))
    (fun n x => Real.rpow_nonneg (clip_nonneg _ _ _) _) (uniform_cutoff hr hd hv) ?_
  filter_upwards with x
  have ht : Tendsto (fun n => clip v n x ^ power r) atTop (𝓝 (‖v x‖^power r)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖v x‖)] with n hn
    simp [clip,min_eq_left hn]
  exact (ENNReal.tendsto_ofReal ht).liminf_eq.ge

/-- Endpoint membership and measured norm estimate in the reciprocal
index convention, using only mass and the intrinsic jump integral. -/
theorem embedding (hr : r ∈ Ioo (0:ℝ) 1) (hd : Density μ c)
    (hv : v ∈ (fractionalClass E μ r).space) :
    MemLp v (index (1-r)) μ ∧ (eLpNorm v (index (1-r)) μ).toReal ≤
      cost r c*(fractionalClass E μ r).size v := by
  have hp : 0 < power r := lt_trans (by norm_num) (two_lt hr)
  have hn := ENNReal.ofReal_pos.mpr hp |>.ne'
  have hc : 0 ≤ cost r c := Real.sqrt_nonneg _
  have hm := (fractionalClass E μ r).nonneg v
  obtain ⟨hi,hb⟩ := power_integral hr hd hv
  rw [index_eq hr]
  have h : MemLp v (ENNReal.ofReal (power r)) μ := by
    rw [← integrable_norm_rpow_iff (Lp.memLp v).1 hn ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp.le]
    exact hi
  refine ⟨h,?_⟩
  have ht : 0 ≤ ∫ x, ‖v x‖^power r ∂μ := integral_nonneg fun _ => by positivity
  rw [h.eLpNorm_eq_integral_rpow_norm hn ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hp.le,
    ENNReal.toReal_ofReal (by positivity)]
  refine (Real.rpow_le_rpow ht hb (inv_nonneg.mpr hp.le)).trans_eq ?_
  rw [← Real.rpow_mul (by positivity),mul_inv_cancel₀ hp.ne',Real.rpow_one]

end Critical

end CNSAV.Domain
