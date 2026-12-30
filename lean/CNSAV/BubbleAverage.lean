import CNSAV.RedSamples
import CNSAV.VertexValues

/-! A strictly positive, shape-independent mean for the physical cubic MINI bubble. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {x y z c : Plane} {φ : Plane → ℝ} {f : Plane → Plane}
    {s t a C : ℝ} {p q : Scalar Ω} {u v : Velocity Ω} {B : Radii Ω}
variable {n : ℕ} {h A κ : ℝ} {mesh : Triangulation Ω n h A}
    {T U : Triangle} {i j : Fin n} {ψ : Plane → ℝ} {r d M : ℝ}
    {b g w : Plane} {e : Element} {k : Plane → ℝ}
namespace Mixed
open Fan
variable {l m r₁ : Fin 3} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Plane → ℝ} {p₀ : Plane}

/-- The fixed reference product of the three barycentric coordinates. -/
noncomputable def profile (x : Plane) : ℝ := x 0*x 1*(1-x 0-x 1)

/-- The polynomial defining the MINI enrichment pulls back exactly to the reference product. -/
theorem profile_pull (T : Triangle) (x : Plane) : T.bubble (T.map x)=profile x := by
  simp [Triangle.bubble,Triangle.coordinate,Triangle.map,profile]

/-- The reference bubble is positive on the whole open reference triangle. -/
theorem profile_pos (hx : x ∈ interior reference) : 0 < profile x := by
  obtain ⟨h₀,h₁,h₂⟩ := (reference_open _).mp hx
  exact mul_pos (mul_pos h₀ h₁) (by linarith)

/-- A zero boundary trace on the full element, including the vertices. -/
theorem bubble_zero (hx : x ∈ T.cell) (hn : x ∉ interior T.cell) : T.bubble x=0 := by
  obtain ⟨z,hz,rfl⟩ := hx
  rw [T.map_inside,reference_open] at hn
  obtain ⟨h₀,h₁,h₂⟩ := (reference_iff _).mp hz
  rw [profile_pull,profile]
  rcases h₀.eq_or_lt with he|hp
  · rw [← he,zero_mul,zero_mul]
  rcases h₁.eq_or_lt with he|hq
  · rw [← he,mul_zero,zero_mul]
  rw [show 1-z 0-z 1=0 by linarith only [h₂,not_lt.mp (fun h => hn ⟨hp,hq,h⟩)],mul_zero]

/-- The mean is computed once on the reference triangle. -/
noncomputable def meanBubble :=
  (∫ x in interior reference, profile x)/volume.real (interior reference)

/-- A strictly positive normalization independent of all mesh and domain data. -/
theorem meanBubble_pos : 0 < meanBubble := by
  have h : (interior reference).Nonempty := ⟨!₂[1/4,1/4],(reference_open _).mpr (by norm_num)⟩
  have hm := isOpen_interior.measure_pos volume h
  have hfin := measure_mono interior_subset |>.trans_lt
    (compact_reference.measure_lt_top (μ := volume))
  have hi : IntegrableOn profile (interior reference) :=
    ((show Continuous profile by unfold profile; fun_prop).continuousOn.integrableOn_compact
      compact_reference).mono_set interior_subset
  refine div_pos ?_ (ENNReal.toReal_pos hm.ne' hfin.ne)
  rw [integral_pos_iff_support_of_nonneg_ae _ hi]
  · rw [Measure.restrict_apply' isOpen_interior.measurableSet]
    exact hm.trans_le (measure_mono fun z hz => ⟨(profile_pos hz).ne',hz⟩)
  · exact (ae_restrict_mem isOpen_interior.measurableSet).mono fun _ hx => (profile_pos hx).le

/-- The integral equals the same constant times the area for every affine cell. -/
theorem mean_identity (T : Triangle) :
    (∫ x in interior T.cell, T.bubble x)=meanBubble*volume.real (interior T.cell) := by
  have hm : volume.real (interior reference) ≠ 0 := by
    intro h
    have he := meanBubble_pos
    simp [meanBubble,h] at he
  have hv := T.cell_integral (fun _ => (1:ℝ))
  simp [smul_eq_mul] at hv
  rw [T.cell_integral,hv,meanBubble,smul_eq_mul]
  simp_rw [profile_pull]
  field_simp

end Mixed

end CNSAV.Domain
