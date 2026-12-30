import CNSAV.FixedKernel
import CNSAV.RegularHigh

/-! Density of smooth compactly supported fields in both intrinsic full-plane spaces. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace Upper
variable {r s d M C : ℝ} {p t : Plane} {k : Plane → ℝ} {x y : Whole Plane}

private noncomputable def mass : ClassNorm (Whole Plane) where
  space := ⊤
  size := Norm.norm
  nonneg := norm_nonneg
  add x _ y _ := norm_add_le x y
  neg x _ := norm_neg x
  zero := norm_zero

private theorem dense_mass : Core mass planeSmooth := by
  intro x _
  choose y hy ht using fun n => plane_dense x (radiusSeq n) (radiusSeq_pos n)
  refine ⟨y,hy,squeeze_zero (fun n => mass.nonneg _) ?_
    (tendsto_nhds_of_tendsto_nhdsWithin radiusSeq_limit)⟩
  intro n
  exact (norm_sub_rev (y n) x).trans_le (ht n)

/-- Density at order `r` by approximating in mass inside a fixed
convolution and then sending its radius to zero. -/
theorem low_core (hr : r ∈ Ioo (0:ℝ) 1) : Core (wholeLow r) planeSmooth := by
  refine compact_selection (fun _ hx => (first_low hr (smooth_subset_first hx)).1)
    ?_ (fun _ hx => regular_low hr hx) ?_
  · intro x _ s hs
    rw [regularize_eq hs]
    exact (kernel_low hr _ _).1
  · intro x _ s hs ε he
    rw [regularize_eq hs]
    exact kernel_dense _ (show planeSmooth ≤ mass.space from le_top) dense_mass
      (fun y _ => (kernel_low hr (scaled_density hs).toKernel y).2)
      (show x ∈ mass.space from Submodule.mem_top) he

/-- Density at order `1+r` by smoothing the H¹ core, using the two
commuting derivatives to control the stronger norm. -/
theorem high_core (hr : r ∈ Ioo (0:ℝ) 1) : Core (wholeHigh r) planeSmooth := by
  refine compact_selection (smooth_high hr)
    (fun _ hx _ hs => regular_high_mem hr hx.1 hs) (fun _ hx => regular_high hr hx) ?_
  intro x hx s hs ε he
  rw [regularize_eq hs]
  exact kernel_dense _ smooth_subset_first first_core
    (fun _ hy => kernel_high hr (scaled_density hs).toKernel hy) hx.1 he

end Upper

end CNSAV.Domain
