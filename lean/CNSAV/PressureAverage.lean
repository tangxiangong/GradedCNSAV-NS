import CNSAV.PressureOscillation
import CNSAV.StripMass

/-! Moment-free vertex data for first-order pressures from contractions of the whole polygon. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {x y z c : Plane} {φ : Plane → ℝ} {f : Plane → Plane}
    {s t a C : ℝ} {p q : Scalar Ω} {u v : Velocity Ω} {B : Radii Ω}
variable {n : ℕ} {h A κ : ℝ} {mesh : Triangulation Ω n h A}
    {T : Triangle} {i : Fin n} {ψ : Plane → ℝ}
    {X : Whole ℝ} {G : Whole (Plane →L[ℝ] ℝ)}
namespace AffinePressure

/-- Complete the square about the physical mean of an integrable
scalar. The right side needs integrability only at the chosen center. -/
theorem mean_bound (hi : Integrable φ (area Ω)) (a : ℝ)
    (hj : Integrable (fun y => ‖a-φ y‖^2) (area Ω)) :
    (area Ω).real univ*‖(∫ y, φ y ∂area Ω)/(area Ω).real univ-a‖^2 ≤
      ∫ y, ‖a-φ y‖^2 ∂area Ω := by
  let V := (area Ω).real univ
  let m := (∫ y, φ y ∂area Ω)/V-a
  have h : (∫ y, φ y ∂area Ω)=(m+a)*V := by
    unfold m
    rw [sub_add_cancel,div_mul_cancel₀ _ (area_positive Ω).ne']
  have he := integral_mono ((hi.const_mul (2*m)).sub
    (integrable_const (2*m*a+m^2))) hj fun x => by
      simp only [Pi.sub_apply,Real.norm_eq_abs,sq_abs]
      nlinarith only [sq_nonneg (φ x-a-m)]
  simp only [Pi.sub_apply] at he
  rw [integral_sub (hi.const_mul _) (integrable_const _),integral_const_mul,
    integral_const,smul_eq_mul,h] at he
  change V*‖m‖^2 ≤ _
  rw [Real.norm_eq_abs,sq_abs]
  exact le_trans (le_of_eq (by unfold V; ring)) he

/-- The prescribed contraction factor is positive even on a very
fine mesh, and works without any lower bound on the local vertex angle. -/
noncomputable def ratio (Ω : Polygon) (h : ℝ) := h/(1+diam Ω.region)

/-- Averages are taken on a copy of the polygon with the chosen
vertex fixed and every other point contracted toward it. -/
noncomputable def values (Ω : Polygon) (h : ℝ) (X : Whole ℝ) (y : Plane) :=
  (∫ z, X (zoom y (ratio Ω h) z) ∂area Ω)/(area Ω).real univ

/-- The averaging point belongs to the original polygon and is
less than two mesh diameters from any point on the same element. -/
theorem nearby (hh : 0 < h) (hd : h ≤ diam Ω.region)
    (hy : y ∈ closure Ω.region) (hx : dist y x ≤ h) (hz : z ∈ Ω.region) :
    zoom y (ratio Ω h) z ∈ Ω.region ∩ ball x (2*h) := by
  have hd₀ : 0 < 1+diam Ω.region := by positivity
  have ha : 0 < ratio Ω h := div_pos hh hd₀
  have hb : ratio Ω h ≤ 1 := (div_le_one hd₀).mpr (by linarith only [hd])
  refine ⟨?_,mem_ball.mpr ((dist_triangle _ y _).trans_lt ?_)⟩
  · rw [show zoom y (ratio Ω h) z=(1-ratio Ω h) • y+ratio Ω h • z by unfold zoom; module]
    exact interior_subset (Ω.convex.combo_closure_interior_mem_interior hy
      (by rwa [Ω.isOpen.interior_eq]) (sub_nonneg.mpr hb) ha (sub_add_cancel _ _))
  · have hd' := dist_le_diam_of_mem Ω.bounded.closure (subset_closure hz) hy
    rw [diam_closure] at hd'
    have hi := mul_lt_mul_of_pos_left (hd'.trans_lt (lt_one_add _)) ha
    rw [ratio,div_mul_cancel₀ _ hd₀.ne'] at hi
    rw [zoom,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ha.le,
      ← dist_eq_norm,ratio]
    linarith only [hi,hx]

/-- The mean squared error at each candidate vertex is bounded by
one common local integral, valid for an arbitrary mass field. -/
theorem values_error (hh : 0 < h) (hd : h ≤ diam Ω.region)
    (hy : y ∈ closure Ω.region) (hx : dist y x ≤ h) (X : Whole ℝ) :
    (area Ω).real univ*‖values Ω h X y-X x‖^2 ≤
      (ratio Ω h)⁻¹^2*∫ z, near Ω h X x z := by
  have ha : 0 < ratio Ω h := by unfold ratio; positivity
  have hi := (restrict_mem Ω ((zoom_mem y ha X).toLp _)).integrable (by norm_num)
  have hi' : Integrable (fun z => X (zoom y (ratio Ω h) z)) (area Ω) :=
    hi.congr (ae_restrict_of_ae (zoom_mem y ha X).coeFn_toLp)
  let g := near Ω h X x
  have hj := BoundaryStrip.zoom_finite y ha (near_integrable Ω h X x)
  have he : (fun z => ‖X x-X (zoom y (ratio Ω h) z)‖^2) =ᵐ[area Ω]
      (fun z => g (zoom y (ratio Ω h) z)) := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hz
    exact (indicator_of_mem (nearby hh hd hy hx hz) (fun y => ‖X x-X y‖^2)).symm
  refine (mean_bound hi' (X x) (hj.integrableOn.congr_fun_ae he.symm)).trans ?_
  rw [integral_congr_ae he]
  have hm : StronglyMeasurable g := by
    exact (((stronglyMeasurable_const.sub (Lp.stronglyMeasurable X)).norm.pow 2).indicator
      (Ω.isOpen.measurableSet.inter measurableSet_ball))
  refine (integral_mono_measure Measure.restrict_le_self
    (Eventually.of_forall fun _ => near_nonneg _ _ _ _ _) hj).trans_eq ?_
  exact zoom_integral y ha hm

end AffinePressure

end CNSAV.Domain
