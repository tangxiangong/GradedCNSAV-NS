import CNSAV.PlaneSolenoidal

/-! Transport and compact restriction of the plane divergence equation. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ} {hs : strong Ω ≤ bounded Ω}
variable {x y z : Whole Plane} {G H : Whole Tensor} {φ : Plane → ℝ} {f : Plane → Plane}
variable {c t : Plane} {s d : ℝ} {B : Radii Ω}

/-- An affine dilation preserves weak solenoidality on the whole plane. -/
theorem scaleAt_free (c : Plane) (hp : 0 < s) (hx : x ∈ planeFree) :
    scaleAt c s Plane x ∈ planeFree := by
  apply plane_free_iff.mpr
  intro φ hφ
  let ψ := φ ∘ zoom c s⁻¹
  have ht := zoom_test c (inv_pos.mpr hp) hφ
  have hn : Continuous (nabla ψ) := (show ContDiff ℝ ∞ (nabla ψ) from
    (contDiff_piLp _).mpr fun _ => (ht.1.fderiv_right (by simp)).clm_apply contDiff_const).continuous
  have h := zoom_integral (f := fun t => ⟪nabla ψ t,x t⟫) c hp
    (hn.stronglyMeasurable.inner (Lp.stronglyMeasurable x))
  rw [plane_free_iff.mp hx ψ ht,smul_zero] at h
  have he (t : Plane) : nabla ψ (zoom c s t)=s⁻¹ • nabla φ t := zoom_nabla c hp hφ.1 t
  simp only [he,real_inner_smul_left] at h
  rw [integral_const_mul] at h
  refine Eq.trans ?_ ((mul_eq_zero.mp h).resolve_left (inv_ne_zero hp.ne'))
  exact integral_congr_ae ((scaleAt_ae c hp x).mono fun t ht =>
    congrArg (fun z => ⟪nabla φ t,z⟫) ht)

/-- Restrict a solenoidal plane field whose restriction is no-slip.
Compact polygon tests are also full-plane tests, and the zero trace
then supplies the normal boundary condition. -/
theorem localize_free_dir (hd : TraceDensity Ω) (hx : x ∈ planeFree)
    (hu : localize Ω Plane x ∈ dir Ω) : helm Ω (localize Ω Plane x)=localize Ω Plane x := by
  apply helm_fixed.mpr
  apply dir_free hd hu
  apply scalar_separate
  intro φ hφ
  have ht : TestOn univ φ := ⟨hφ.smooth,hφ.compact,subset_univ _⟩
  rw [divergence_test hφ hu,hφ.gradQ,rep_pair,neg_eq_zero]
  refine Eq.trans ?_ (plane_free_iff.mp hx φ ht)
  apply integral_congr_ae
  have he := (rep_ae _).trans (localize_ae Ω x)
  filter_upwards [hφ.nabla.representative,(ae_restrict_iff' Ω.isOpen.measurableSet).mp he]
    with t ht he
  rw [ht]
  by_cases h : t ∈ Ω.region
  · rw [he h]
  · have hz : nabla φ t=0 := by
      by_contra hn
      exact h (hφ.nabla.inside (subset_closure hn))
    rw [hz,inner_zero_left,inner_zero_left]

end CNSAV.Domain
