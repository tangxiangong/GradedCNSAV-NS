import CNSAV.KernelCore
import CNSAV.RegularLow

/-! Convergence by smoothing at order one plus a fractional exponent. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace Upper
variable {r s d M C : ℝ} {p t : Plane} {k : Plane → ℝ} {x y : Whole Plane}

/-- Smoothing and a weak partial derivative commute for every positive radius. -/
theorem regular_partial (hx : x ∈ wholeFirst.space) (hs : 0 < s) (j : Fin 2) :
    wholePartial j (regularize Plane s x)=regularize Plane s (wholePartial j x) := by
  rw [regularize_eq hs,regularize_eq hs,partial_kernel _ hx]

/-- A positive-scale mollification has one more derivative than is
needed for membership in the higher space. -/
theorem regular_high_mem (hr : r ∈ Ioo (0:ℝ) 1) (hx : x ∈ wholeFirst.space) (hs : 0 < s) :
    regularize Plane s x ∈ (wholeHigh r).space := by
  rw [regularize_eq hs]
  refine (whole_characterization ((scaled_density hs).gradient x).1 (r := r) ?_).1
  intro j
  rw [partial_kernel _ hx]
  exact (first_low hr ((scaled_density hs).gradient _).1).1

/-- Combining convergence of both fractional columns with convergence
in mass gives convergence at order one plus `r`. -/
theorem regular_high (hr : r ∈ Ioo (0:ℝ) 1) (hx : x ∈ (wholeHigh r).space) :
    Tendsto (fun s => (wholeHigh r).size (regularize Plane s x-x)) (𝓝[>] 0) (𝓝 0) := by
  have ht (j : Fin 2) :
      Tendsto (fun s => (wholeLow r).size (wholePartial j (regularize Plane s x-x)))
        (𝓝[>] 0) (𝓝 0) := by
    apply (regular_low hr (partial_low hx j).1).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [map_sub,regular_partial hx.1 hs]
  have h := ((tendsto_iff_norm_sub_tendsto_zero.mp (regularize_limit x)).add (ht 0)).add (ht 1)
  rw [add_zero,add_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun s => (wholeHigh r).nonneg _) ?_ h
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hm := (wholeHigh r).space.sub_mem (regular_high_mem hr hx.1 hs) hx
  exact (whole_characterization hm.1 (fun j => (partial_low hm j).1)).2

end Upper

end CNSAV.Domain
