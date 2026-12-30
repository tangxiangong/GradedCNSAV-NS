import CNSAV.ScaledMass
import CNSAV.PlaneSmooth

/-! Closed essential supports of plane fields and their images under homothety. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ} {hs : strong Ω ≤ bounded Ω}
variable {x y z : Whole Plane} {G H : Whole Tensor} {φ : Plane → ℝ} {f : Plane → Plane}
variable {c t : Plane} {s d : ℝ} {B : Radii Ω}
open TopologicalSpace

/-- Open sets on which a mass field vanishes almost everywhere. -/
def nullOpen (x : Whole Plane) := {U : Set Plane | IsOpen U ∧ x =ᵐ[volume.restrict U] 0}

/-- Closed essential support of an L² equivalence class. -/
def carrier (x : Whole Plane) := (⋃₀ nullOpen x)ᶜ

/-- The essential support is closed. -/
theorem closed_carrier (x : Whole Plane) : IsClosed (carrier x) :=
  (isOpen_sUnion (s := nullOpen x) (fun _ h => h.1)).isClosed_compl

/-- Outside the closed essential support the mass representative
vanishes a.e. Second countability avoids taking an arbitrary union
of exceptional null sets. -/
theorem carrier_ae (x : Whole Plane) : ∀ᵐ t ∂volume, t ∉ carrier x → x t=0 := by
  obtain ⟨T,ht,hs,he⟩ := isOpen_sUnion_countable (nullOpen x)
    (fun _ h => h.1)
  have h : x =ᵐ[volume.restrict (carrier x)ᶜ] 0 := by
    rw [carrier,compl_compl,← he,sUnion_eq_biUnion]
    exact (ae_restrict_biUnion_iff _ ht _).mpr fun _ hU => (hs hU).2
  exact (ae_restrict_iff' (closed_carrier x).measurableSet.compl).mp h

/-- A closed set outside which the field vanishes contains its
essential support. -/
theorem carrier_subset {S : Set Plane} (hs : IsClosed S)
    (h : ∀ᵐ t ∂volume, t ∉ S → x t=0) : carrier x ⊆ S := by
  intro t ht
  by_contra hn
  exact ht (mem_sUnion.mpr ⟨Sᶜ,⟨hs.isOpen_compl,
    (ae_restrict_iff' hs.measurableSet.compl).mpr h⟩,hn⟩)

/-- For continuous representatives the topological support lies
in the closed essential support. -/
theorem support_subset_carrier (hf : Continuous f) (he : x =ᵐ[volume] f) :
    tsupport f ⊆ carrier x := by
  apply closure_minimal _ (closed_carrier x)
  intro t ht
  by_contra hn
  have ho := (closed_carrier x).isOpen_compl
  have h : f =ᵐ[volume.restrict (carrier x)ᶜ] 0 := by
    apply (ae_restrict_iff' ho.measurableSet).mpr
    filter_upwards [he,carrier_ae x] with z hz ha ha'
    exact hz.symm.trans (ha ha')
  exact ht (Measure.eqOn_open_of_ae_eq h ho hf.continuousOn continuous_zero.continuousOn hn)

/-- Zero extension is supported in the closed polygon. -/
theorem carrier_spread (u : Velocity Ω) : carrier (spread Ω Plane u) ⊆ closure Ω.region := by
  apply carrier_subset isClosed_closure
  filter_upwards [spread_ae u] with t ht hn
  exact ht.trans (indicator_of_notMem (fun h => hn (subset_closure h)) _)

/-- Support transports to the inverse image under the expanding map. -/
theorem carrier_zoom (c : Plane) (hp : 0 < s) (x : Whole Plane) :
    carrier (scaleAt c s Plane x) ⊆ zoom c s ⁻¹' carrier x := by
  apply carrier_subset ((closed_carrier x).preimage (zoom_smooth _ _).continuous)
  filter_upwards [scaleAt_ae c hp x,(zoom_quasi c hp).ae (carrier_ae x)] with t ht hy hn
  exact ht.trans (hy hn)

/-- In the inward dilation notation the support lies in the image
under the physical shrinking map. -/
theorem carrier_shrink (B : Radii Ω) (hd : d ∈ Ioo (0:ℝ) (1/2)) (x : Whole Plane) :
    carrier (scaleAt B.center (1-d)⁻¹ Plane x) ⊆ B.shrink d '' carrier x := by
  have hp : 0 < 1-d := by linarith [hd.2]
  intro t ht
  refine ⟨_,carrier_zoom _ (inv_pos.mpr hp) x ht,?_⟩
  have he (w) : B.shrink d w=zoom B.center (1-d) w := by unfold Radii.shrink zoom; module
  exact (he _).trans (inverse_zoom B.center hp t)

/-- When the support lies inside the domain, restriction produces
the exact smooth test, with its whole support strictly interior. -/
theorem localize_smooth (hf : ContDiff ℝ ∞ f) (he : x =ᵐ[volume] f)
    (hs : carrier x ⊆ Ω.region) : localize Ω Plane x ∈ core Ω Plane := by
  have ht : Test Ω f := ⟨hf,(support_subset_carrier hf.continuous he).trans hs⟩
  have h : localize Ω Plane x=ht.mass := Lp.ext ((localize_ae Ω _).trans
    (EventuallyEq.trans (ae_restrict_of_ae he) ht.mass_ae.symm))
  rw [h]
  exact ht.member

end CNSAV.Domain
