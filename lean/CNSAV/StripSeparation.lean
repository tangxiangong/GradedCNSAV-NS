import CNSAV.StripMotion

/-! Nonoverlap of the moved strips for each fixed averaging center. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace BoundaryStrip
variable {B : Radii Ω} {r t d s K : ℝ} {N i j : ℕ}
    {x y z : Plane}

/-- The image of the thin strip under the indicated homothety,
defined as the preimage by its explicit inverse. -/
def band (B : Radii Ω) (t : ℝ) (z : Plane) (i : ℕ) : Set Plane :=
  (zoom z (1-amount t i)⁻¹) ⁻¹' (strip B t)

/-- These image sets are Borel. -/
theorem measurable_band (B : Radii Ω) (t : ℝ) (z : Plane) (i : ℕ) :
    MeasurableSet (band B t z i) :=
  (open_strip B t).measurableSet.preimage (zoom_meas _ _)

/-- The affine image is contained in the larger strip. -/
theorem Parameters.band_subset (a : Parameters B r K N) (ht : 0 < t) (hk : K*t ≤ 1)
    (hi : i < N) (hz : z ∈ ball B.center B.a) :
    band B t z i ⊆ strip B (K*t) := by
  intro y hy
  have hp : 0 < 1-amount t i := by linarith [(a.amount_bounds ht hk hi).2.2]
  have h := (a.move ht hk hi hz (x := zoom z (1-amount t i)⁻¹ y) hy).1
  rwa [inverse_zoom _ hp] at h

/-- If two moved points agree then the earlier preimage would lie
too far inside the domain to belong to the original strip. -/
theorem Parameters.separate (a : Parameters B r K N) (ht : 0 < t) (hk : K*t ≤ 1)
    (hz : z ∈ ball B.center B.a) (hij : i < j) (hj : j < N) :
    Disjoint (band B t z i) (band B t z j) := by
  refine disjoint_left.mpr ?_
  intro y hi h
  let u := 1-amount t i
  let v := 1-amount t j
  have hi' := a.amount_bounds ht hk (hij.trans hj)
  have hj' := a.amount_bounds ht hk hj
  have hu : 0 < u := by unfold u; linarith [hi'.2.2]
  have hv : 0 < v := by unfold v; linarith [hj'.2.2]
  have hs : t ≤ 1-v/u := by
    rw [le_sub_comm,div_le_iff₀ hu]
    have h' : u ≤ 1 := by unfold u; linarith [hi'.1]
    have hn : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
    have hl : v ≤ u-t := by unfold u v amount; nlinarith only [mul_le_mul_of_nonneg_right hn ht.le]
    linarith only [hl,mul_le_mul_of_nonneg_left h' ht.le]
  obtain ⟨_,w,hw,hd⟩ := in_strip.mp (show zoom z u⁻¹ y ∈ strip B t from hi)
  have he : zoom z (1-(1-v/u)) (zoom z v⁻¹ y)=zoom z u⁻¹ y := by
    rw [sub_sub_cancel,zoom,zoom,add_sub_cancel_left,smul_smul,show v/u*v⁻¹=u⁻¹ by field_simp]
    rfl
  have ho := interior_distance hz (show zoom z v⁻¹ y ∈ Ω.region from
    (show zoom z v⁻¹ y ∈ strip B t from h).1)
    (ht.trans_le hs) (sub_le_self _ (by positivity)) hw
  rw [he] at ho
  exact hd.not_ge ((mul_le_mul_of_nonneg_left hs B.pos.le).trans ho)

/-- Pairwise disjointness holds at every center in the fixed ball. -/
theorem Parameters.disjoint (a : Parameters B r K N) (ht : 0 < t) (hk : K*t ≤ 1)
    (hz : z ∈ ball B.center B.a) :
    (↑(Finset.range N) : Set ℕ).PairwiseDisjoint (band B t z) := by
  intro i hi j hj hne
  rcases lt_or_gt_of_ne hne with h|h
  · exact a.separate ht hk hz h (Finset.mem_range.mp hj)
  · exact (a.separate ht hk hz h (Finset.mem_range.mp hi)).symm

end BoundaryStrip

end CNSAV.Domain
