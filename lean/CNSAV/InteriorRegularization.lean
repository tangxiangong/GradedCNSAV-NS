import CNSAV.ApproximateIdentity

/-! Restriction of a plane solenoidal field whose essential support is interior. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ} {hs : strong Ω ≤ bounded Ω}
variable {x y z : Whole Plane} {G H : Whole Tensor} {φ : Plane → ℝ} {f : Plane → Plane}
variable {c t : Plane} {s d : ℝ} {B : Radii Ω}

/-- A compactly supported field inside Ω can be smoothed without
leaving Ω. The small support radius is chosen after fixing the field. -/
theorem regularize_inside (h : carrier x ⊆ Ω.region) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), localize Ω Plane (regularize Plane s x) ∈ core Ω Plane := by
  have hc := Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨closed_carrier x,Ω.bounded.subset h⟩
  obtain ⟨δ,hδ,hm⟩ := hc.exists_cthickening_subset_open Ω.isOpen h
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with s hs hsd
  have hp : 0 < s := hs
  have a := scaled_density hp
  rw [regularize_eq hp]
  apply localize_smooth (a.smoothing x) (a.mass_ae x)
  intro t ht
  obtain ⟨y,hy,z,hz,rfl⟩ := a.support_sum x hp.le a.radius ht
  apply hm
  apply Metric.mem_cthickening_of_dist_le _ y _ _ hy
  rw [dist_eq_norm,add_sub_cancel_left]
  exact hz.trans (show s < δ from hsd).le

/-- A solenoidal mass field supported strictly inside Ω restricts to
the physical solenoidal space. This proof does not assume boundary
regularity of the field. -/
theorem localize_free (hd : TraceDensity Ω) (hx : x ∈ planeFree)
    (hs : carrier x ⊆ Ω.region) : helm Ω (localize Ω Plane x)=localize Ω Plane x := by
  have ht := ((localize Ω Plane).continuous.tendsto x).comp (regularize_limit x)
  apply tendsto_nhds_unique (((helm Ω).continuous.tendsto _).comp ht)
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin,regularize_inside hs] with s h h₁
  have hp : 0 < s := h
  have hf : regularize Plane s x ∈ planeFree := by
    rw [regularize_eq hp]; exact (scaled_density hp).free hx
  exact (localize_free_dir hd hf (core_strong _ h₁).1).symm

end CNSAV.Domain
