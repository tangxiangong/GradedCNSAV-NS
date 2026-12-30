import CNSAV.FirstLow
import CNSAV.FractionalColumns

/-! Compact smooth convolutions and their ordinary weak derivatives in the full plane. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace Upper
variable {r s d M C : ℝ} {p t : Plane} {k : Plane → ℝ} {x y : Whole Plane}

/-- The partial derivative of a smooth compact field is again a smooth compact field. -/
theorem partial_smooth (hx : x ∈ planeSmooth) (j : Fin 2) : wholePartial j x ∈ planeSmooth := by
  obtain ⟨f,hf,hc,he⟩ := hx
  refine ⟨fun z => fderiv ℝ f z (axis j),(hf.fderiv_right (by simp)).clm_apply contDiff_const,
    hc.fderiv_apply ℝ _,?_⟩
  filter_upwards [(columnMap j).coeFn_compLp (wholeGradient x),
    (smooth_first hf hc he).2] with z hz hg
  change (columnMap j).compLp (wholeGradient x) z=_
  rw [hz,hg]
  rfl

/-- A compact smooth field belongs to the higher intrinsic class. -/
theorem smooth_high (hr : r ∈ Ioo (0:ℝ) 1) : planeSmooth ≤ (wholeHigh r).space := by
  intro x hx
  exact (whole_characterization (smooth_subset_first hx)
    (fun j => (first_low hr (smooth_subset_first (partial_smooth hx j))).1)).1

/-- The higher norm bounds both partial derivatives in the lower norm. -/
theorem partial_low (hx : x ∈ (wholeHigh r).space) (j : Fin 2) :
    wholePartial j x ∈ (wholeLow r).space ∧
    (wholeLow r).size (wholePartial j x) ≤ (wholeHigh r).size x := by
  obtain ⟨h,he⟩ := fractional_contract (v := wholeGradient x) (r := r)
    (columnMap j) (column_bound j) hx.2
  exact ⟨h,he.trans (le_add_of_nonneg_left (norm_nonneg _))⟩

/-- A compact convolution preserves the smooth compact class. -/
theorem compact_kernel (a : Kernel k) (hx : x ∈ planeSmooth) :
    a.mass x ∈ planeSmooth := by
  obtain ⟨f,_,hc,he⟩ := hx
  have hg : convolve k x=convolution k f (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
    ext t : 1
    rw [convolve_swap,convolution_eq_swap]
    apply integral_congr_ae
    filter_upwards [he] with p hp
    rw [hp]
    rfl
  refine ⟨convolve k x,a.smoothing _,?_,a.mass_ae _⟩
  rw [hg]
  exact a.compact.convolution _ hc

/-- Convolution commutes with the partial derivatives as a mass identity. -/
theorem partial_kernel (a : Kernel k) (hx : x ∈ wholeFirst.space) (j : Fin 2) :
    wholePartial j (a.mass x)=a.mass (wholePartial j x) := by
  change (columnMap j).compLp (wholeGradient (a.mass x)) =
    a.mass ((columnMap j).compLp (wholeGradient x))
  rw [a.commute hx]
  apply Lp.ext
  filter_upwards [(columnMap j).coeFn_compLp (a.mass (wholeGradient x)),
    a.mass_ae (wholeGradient x),a.mass_ae ((columnMap j).compLp (wholeGradient x))]
    with t ht he hg
  rw [ht,he,hg,convolve_swap,convolve_swap,← (columnMap j).integral_comp_comm
    (a.integrable_swap _ t)]
  apply integral_congr_ae
  filter_upwards [(columnMap j).coeFn_compLp (wholeGradient x)] with p hp
  rw [map_smul,hp]

end Upper

end CNSAV.Domain
