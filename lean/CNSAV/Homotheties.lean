import CNSAV.PlaneMass
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Planar and two-point Jacobians for a dilation about any center. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ}
variable {x y z : Whole Plane} {G H : Whole Tensor} {φ : Plane → ℝ} {f : Plane → Plane}
variable {c t : Plane} {s d : ℝ} {B : Radii Ω}

/-- Evaluate at a point expanded by factor s about c. -/
noncomputable def zoom (c : Plane) (s : ℝ) (t : Plane) := c+s • (t-c)

/-- Smoothness of the homothety. -/
theorem zoom_smooth (c : Plane) (s : ℝ) : ContDiff ℝ ∞ (zoom c s) :=
  contDiff_const.add (contDiff_const.smul (contDiff_id.sub contDiff_const))

/-- Measurability of the homothety. -/
theorem zoom_meas (c : Plane) (s : ℝ) : Measurable (zoom c s) :=
  (zoom_smooth c s).continuous.measurable

/-- An inverse zoom about the same center. -/
theorem zoom_inverse (c : Plane) (hs : 0 < s) (t : Plane) :
    zoom c s⁻¹ (zoom c s t)=t := by
  rw [zoom,zoom,add_sub_cancel_left,inv_smul_smul₀ hs.ne',add_sub_cancel]

/-- The reverse composition is also the identity. -/
theorem inverse_zoom (c : Plane) (hs : 0 < s) (t : Plane) :
    zoom c s (zoom c s⁻¹ t)=t := by
  simpa using zoom_inverse c (inv_pos.mpr hs) t

/-- The affine homothety is a homeomorphism. -/
noncomputable def zoomHomeo (c : Plane) (hs : 0 < s) : Plane ≃ₜ Plane :=
  ⟨⟨zoom c s,zoom c s⁻¹,zoom_inverse c hs,inverse_zoom c hs⟩,
    (zoom_smooth _ _).continuous,(zoom_smooth _ _).continuous⟩

/-- The inverse area Jacobian is s⁻². -/
theorem zoom_map (c : Plane) (hs : 0 < s) :
    Measure.map (zoom c s) volume=ENNReal.ofReal (s⁻¹^2) • volume := by
  have ha := measurePreserving_add_left volume c
  have hb := measurePreserving_add_right volume (-c)
  have h : zoom c s=(fun x => c+x) ∘ (fun x : Plane => s • x) ∘ (fun x => x+ -c) := by
    ext x
    simp [zoom,sub_eq_add_neg]
  have hm : Measurable (fun x : Plane => s • x) := measurable_const.smul measurable_id
  rw [h,← Measure.map_map ha.measurable (hm.comp hb.measurable),
    ← Measure.map_map hm hb.measurable,hb.map_eq,Measure.map_addHaar_smul _ hs.ne',
    Measure.map_smul,ha.map_eq]
  simp [Plane,finrank_euclideanSpace,abs_of_pos hs,inv_pow]

/-- Composition with the expansion carries null sets to null preimages. -/
theorem zoom_quasi (c : Plane) (hs : 0 < s) :
    Measure.QuasiMeasurePreserving (zoom c s) volume volume :=
  ⟨zoom_meas _ _,by rw [zoom_map c hs]; exact Measure.smul_absolutelyContinuous⟩

/-- Apply the same change of variables at both evaluation points.
The product Jacobian keeps both independent area factors. -/
theorem zoom_pair_map (c : Plane) (hs : 0 < s) :
    Measure.map (Prod.map (zoom c s) (zoom c s)) volume=
      ENNReal.ofReal (s⁻¹^2) • ENNReal.ofReal (s⁻¹^2) • volume := by
  have hm := zoom_meas c s
  rw [Measure.volume_eq_prod,← Measure.map_prod_map _ _ hm hm,zoom_map c hs,
    Measure.prod_smul_right,Measure.prod_smul_left]

end CNSAV.Domain
