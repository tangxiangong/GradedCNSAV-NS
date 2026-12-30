import CNSAV.ActualFields

/-! Compactly supported smooth representatives on the polygon.
Boundedness of the polygon makes each closed support compact. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : Plane → E} {v : Mass Ω E}

/-- A smooth function on the plane supported strictly inside the domain. -/
structure Test (Ω : Polygon) (f : Plane → E) : Prop where
  /-- All classical derivatives exist. -/
  smooth : ContDiff ℝ ∞ f
  /-- The entire closed support lies inside Ω. -/
  inside : tsupport f ⊆ Ω.region

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- A support inclusion from a pointwise zero implication. -/
theorem support_under {g : Plane → F} (h : ∀ x, f x=0 → g x=0) : tsupport g ⊆ tsupport f :=
  closure_mono (fun x hx he => hx (h x he))

namespace Test
variable (hf : Test Ω f)
include hf

/-- Compact support follows from the open polygon being bounded. -/
theorem compact : HasCompactSupport f :=
  Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_tsupport _,Ω.bounded.subset hf.inside⟩

/-- Transfer to a smooth function vanishing wherever f vanishes. -/
theorem transfer {g : Plane → F} (hg : ContDiff ℝ ∞ g) (h : ∀ x, f x=0 → g x=0) :
    Test Ω g := ⟨hg,(support_under h).trans hf.inside⟩

/-- Pointwise linear images are compactly supported inside Ω. -/
theorem linear (L : E →L[ℝ] F) : Test Ω (fun z => L (f z)) :=
  hf.transfer (L.contDiff.comp hf.smooth) (by intro z hz; rw [hz,map_zero])

/-- Directional derivatives at a fixed direction preserve support. -/
theorem along (x : Plane) : Test Ω (fun z => fderiv ℝ f z x) :=
  ⟨(hf.smooth.fderiv_right (by simp)).clm_apply contDiff_const,
   (support_under (f := fderiv ℝ f) (fun z hz => by rw [hz]; rfl)).trans
    ((tsupport_fderiv_subset ℝ).trans hf.inside)⟩

/-- Sums stay inside the union of the original supports. -/
theorem add (hg : Test Ω g) : Test Ω (f+g) :=
  ⟨hf.smooth.add hg.smooth,tsupport_add.trans (union_subset hf.inside hg.inside)⟩

/-- Multiplication by a real scalar preserves smooth tests. -/
theorem scale (a : ℝ) : Test Ω (a • f) :=
  hf.transfer (contDiff_const.smul hf.smooth) (by intro z hz; simp [hz])

/-- Finite moments at every Lebesgue index, including infinity. -/
theorem integrability (p : ℝ≥0∞) : MemLp f p (area Ω) :=
  (hf.smooth.continuous.memLp_of_hasCompactSupport (μ := volume) hf.compact).mono_measure
    Measure.restrict_le_self

/-- The mass vector represented by a compact smooth test. -/
noncomputable def mass (hf : Test Ω f) : Mass Ω E := (hf.integrability 2).toLp f

/-- Its L² representative equals the test almost everywhere in Ω. -/
theorem mass_ae : hf.mass =ᵐ[area Ω] f := (hf.integrability 2).coeFn_toLp

/-- On the whole plane, extending by zero recovers the smooth function. -/
theorem representative : rep hf.mass =ᵐ[volume] f := by
  filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).mp hf.mass_ae] with x hx
  by_cases h : x ∈ Ω.region
  · rw [rep,indicator_of_mem h,hx h]
  · rw [rep,indicator_of_notMem h]
    exact Eq.symm (by by_contra hn; exact h (hf.inside (subset_closure hn)))

/-- All higher Lebesgue norms are finite on the mass class. -/
theorem finite (t : ℝ) : hf.mass ∈ finiteAt Ω E t :=
  (hf.integrability _).ae_eq hf.mass_ae.symm

end Test

/-- Scalar test inclusion in the distributional derivative interface. -/
theorem Test.scalar {φ : Plane → ℝ} (h : Test Ω φ) : TestOn Ω.region φ :=
  ⟨h.smooth,h.compact,h.inside⟩

/-- Smooth compactly supported classes as a linear subspace of L². -/
noncomputable def core (Ω : Polygon) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Submodule ℝ (Mass Ω E) := by
  refine linearClass (fun v => ∃ f, Test Ω f ∧ rep v =ᵐ[volume] f)
    ⟨0,⟨contDiff_const,by simp [tsupport,Function.support]⟩,rep_zero⟩ ?_
  rintro u v ⟨f,hf,hu⟩ ⟨g,hg,hv⟩ c
  exact ⟨_,hf.add (hg.scale c),(rep_add _ _).trans
    (hu.add ((rep_smul c v).trans (hv.const_smul c)))⟩

/-- Smooth test fields give elements of the core. -/
theorem Test.member (hf : Test Ω f) : hf.mass ∈ core Ω E :=
  ⟨f,hf,hf.representative⟩

/-- Each member of the core is represented by a genuine test. -/
theorem core_rep (hv : v ∈ core Ω E) : ∃ f, ∃ hf : Test Ω f, v=hf.mass := by
  obtain ⟨f,hf,he⟩ := hv
  exact ⟨f,hf,rep_ext (ae_restrict_of_ae (he.trans hf.representative.symm))⟩

end CNSAV.Domain
