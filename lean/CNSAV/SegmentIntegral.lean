import CNSAV.SegmentCost

/-! The Jacobian stays uniformly bounded on each outer half-segment in a convex polygon. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {x y z c : Plane} {φ : Plane → ℝ} {f : Plane → Plane}
    {s t a C : ℝ} {p q : Scalar Ω} {u v : Velocity Ω} {B : Radii Ω}

/-- Compact closure of the physical polygon. -/
theorem compact_closure (Ω : Polygon) : IsCompact (closure Ω.region) :=
  Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure,Ω.bounded.closure⟩

/-- Every globally continuous scalar is integrable in the physical measure. -/
theorem area_integrable (Ω : Polygon) (hφ : Continuous φ) : Integrable φ (area Ω) :=
  (hφ.continuousOn.integrableOn_compact (compact_closure Ω)).mono_set subset_closure

private theorem restriction_bound {g : Plane → ℝ} (Ω : Polygon) (hg : Integrable g)
    (hp : ∀ x, 0 ≤ g x) :
    (∫ x, g x ∂area Ω) ≤ ∫ x, g x :=
  integral_mono_measure Measure.restrict_le_self (Eventually.of_forall hp) hg

private theorem integrable_zoom (y : Plane) (ht₀ : 0 < t) {g : Plane → ℝ}
    (hi : Integrable g) : Integrable (fun x => g (zoom y t x)) volume := by
  have he : Integrable g (Measure.map (zoom y t) volume) := by
    rw [zoom_map y ht₀]
    exact hi.smul_measure ENNReal.ofReal_ne_top
  exact he.comp_measurable (zoom_meas y t)

private theorem indicator_positive (Ω : Polygon) (hp : ∀ x, 0 ≤ φ x) (x : Plane) :
    0 ≤ Ω.region.indicator φ x := by
  by_cases h : x ∈ Ω.region
  · rw [indicator_of_mem h]; exact hp x
  simp [h]

private theorem zoom_mass_indicator (Ω : Polygon) (y : Plane) (ht : 0 < t)
    (hφ : Continuous φ) :
    (∫ x, Ω.region.indicator φ (zoom y t x))=t⁻¹^2*(∫ x, φ x ∂area Ω) := by
  have h := zoom_integral y ht (hφ.stronglyMeasurable.indicator Ω.isOpen.measurableSet)
  rw [smul_eq_mul,integral_indicator Ω.isOpen.measurableSet] at h
  exact h

private theorem restrict_zoom {y : Plane} {t : ℝ}
    (hz : ∀ {x}, x ∈ Ω.region → zoom y t x ∈ Ω.region) (φ : Plane → ℝ) :
    (∫ x, φ (zoom y t x) ∂area Ω)=∫ x, Ω.region.indicator φ (zoom y t x) ∂area Ω :=
  integral_congr_ae ((ae_restrict_mem (μ := volume) Ω.isOpen.measurableSet).mono fun _ hx =>
    (indicator_of_mem (hz hx) φ).symm)

/-- Retain the exact inverse area Jacobian for any positive contraction,
including a center on the polygon boundary. -/
theorem zoom_jacobian (hy : y ∈ closure Ω.region) (ht : t ∈ Ioc (0:ℝ) 1)
    (hφ : Continuous φ) (hp : ∀ x, 0 ≤ φ x) :
    (∫ x, φ (zoom y t x) ∂area Ω) ≤ t⁻¹^2*∫ x, φ x ∂area Ω := by
  have hz {x} (hx : x ∈ Ω.region) : zoom y t x ∈ Ω.region := by
    rw [show zoom y t x=(1-t) • y+t • x by unfold zoom; module]
    exact interior_subset (Ω.convex.combo_closure_interior_mem_interior hy
      (by rwa [Ω.isOpen.interior_eq]) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t))
  have hi : IntegrableOn φ Ω.region volume := area_integrable Ω hφ
  have hj := integrable_zoom y ht.1 (hi.integrable_indicator Ω.isOpen.measurableSet)
  have h := restriction_bound Ω hj (fun x => indicator_positive Ω hp (zoom y t x))
  exact (restrict_zoom (y := y) (t := t) hz φ).le.trans
    (h.trans_eq (zoom_mass_indicator Ω y ht.1 hφ))

/-- Area estimate for the average of a nonnegative integrand after
contraction about any point of the open polygon. -/
theorem zoom_average (hy : y ∈ Ω.region) (ht : t ∈ Ioc (1/2:ℝ) 1)
    (hφ : Continuous φ) (hp : ∀ x, 0 ≤ φ x) :
    (∫ x, φ (zoom y t x) ∂area Ω) ≤ 4*∫ x, φ x ∂area Ω := by
  have ht₀ : 0 < t := lt_trans (by norm_num) ht.1
  have hv : t⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ ht₀).mpr (by linarith only [ht.1])
  have ht₁ : t⁻¹^2 ≤ 4 := by nlinarith only [hv,inv_pos.mpr ht₀]
  exact (zoom_jacobian (subset_closure hy) ⟨ht₀,ht.2⟩ hφ hp).trans
    (mul_le_mul_of_nonneg_right ht₁ (integral_nonneg hp))

/-- Product integrability for a continuous function evaluated along the segment. -/
theorem halves_integrable (Ω : Polygon) (y : Plane) (hφ : Continuous φ) :
    Integrable (Function.uncurry (fun x t => φ (zoom y t x)))
      ((area Ω).prod (volume.restrict (Ioc (1/2:ℝ) 1))) := by
  have hc : Continuous (Function.uncurry (fun x t => φ (zoom y t x))) := by
    unfold Function.uncurry zoom
    fun_prop
  rw [area,Measure.prod_restrict]
  exact (hc.continuousOn.integrableOn_compact ((compact_closure Ω).prod isCompact_Icc))
    |>.mono_set (prod_mono subset_closure Ioc_subset_Icc_self)

/-- Fubini and the two-dimensional Jacobian estimate integrated in
the homothety parameter. -/
theorem average_halves (hy : y ∈ Ω.region) (hφ : Continuous φ) (hp : ∀ x, 0 ≤ φ x) :
    (∫ x, ∫ t in Ioc (1/2:ℝ) 1, φ (zoom y t x) ∂volume ∂area Ω) ≤
      2*∫ x, φ x ∂area Ω := by
  let F := fun x t => φ (zoom y t x)
  have hi := halves_integrable Ω y hφ
  rw [integral_integral_swap (f := F) hi]
  have hm := integral_mono_ae hi.integral_prod_right (integrable_const
    (4*∫ x, φ x ∂area Ω)) ((ae_restrict_mem measurableSet_Ioc).mono
      fun _ ht => zoom_average hy ht hφ hp)
  rw [setIntegral_const,Real.volume_real_Ioc,smul_eq_mul] at hm
  norm_num at hm
  exact hm.trans_eq (by ring)

end CNSAV.Domain
