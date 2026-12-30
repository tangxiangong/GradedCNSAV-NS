import CNSAV.LocalSegment

/-! A weighted second-order remainder from the segment fundamental theorem of calculus. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Whole E} {G : Whole (Plane →L[ℝ] E)}
    {f : Plane → E} {g : Plane → Plane →L[ℝ] E}
    {B : Radii Ω} {x y z : Plane} {r s R M : ℝ}
variable {H : Whole (Plane →L[ℝ] Plane →L[ℝ] E)} {h : ℝ} {T : Triangle}
namespace Taylor

/-- The first-order Taylor remainder about x, evaluated at y.
The directional derivative may be given only as a mass representative. -/
noncomputable def remainder (f : Plane → E) (g : Plane → Plane →L[ℝ] E) (y x : Plane) :=
  f y-f x-g x (y-x)

/-- Differentiating the affine prediction at a moving base point
cancels both first-derivative contributions. -/
theorem prediction_derivative (hf : ContDiff ℝ ∞ f) (y z : Plane) (t : ℝ) :
    HasDerivAt (fun s : ℝ => s • fderiv ℝ f (y+s • z) z-f (y+s • z))
      (t • fderiv ℝ (fderiv ℝ f) (y+t • z) z z) t := by
  have ht : HasDerivAt (fun s : ℝ => y+s • z) z t := by
    simpa using ((hasDerivAt_id' t).smul_const z).const_add y
  have h₁ := (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t ht
  have h₂ := ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) _).hasFDerivAt
    |>.comp_hasDerivAt t ht
  have h₃ := h₂.clm_apply (hasDerivAt_const t z)
  simpa only [Function.comp_apply,map_zero,add_zero,one_smul,add_sub_cancel_right,
    Pi.sub_def,Pi.smul_def,Function.comp_def] using ((hasDerivAt_id' t).smul h₃).sub h₁

/-- Exact weighted integral representation along the ray based at y. -/
theorem formula [CompleteSpace E] (hf : ContDiff ℝ ∞ f) (y x : Plane) :
    remainder f (fderiv ℝ f) y x=∫ t in Ioc (0:ℝ) 1,
      t • fderiv ℝ (fderiv ℝ f) (zoom y t x) (x-y) (x-y) := by
  have hd := (hf.fderiv_right (m := ∞) (by simp)).continuous_fderiv (by simp)
  have hc : Continuous (fun t : ℝ => t • fderiv ℝ (fderiv ℝ f) (y+t • (x-y)) (x-y) (x-y)) :=
    continuous_id.smul (((hd.comp (continuous_const.add
      (continuous_id.smul continuous_const))).clm_apply continuous_const).clm_apply continuous_const)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => prediction_derivative hf y (x-y) t) (hc.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one] at he
  simp only [one_smul,zero_smul,add_zero,add_sub_cancel,zero_sub] at he
  unfold remainder zoom
  rw [he,← neg_sub x y,map_neg]
  abel

/-- Squared pointwise remainder, with the exact radial weight t²
needed to integrate all the way to a vertex in dimension two. -/
theorem square [CompleteSpace E] (hf : ContDiff ℝ ∞ f) (y x : Plane) :
    ‖remainder f (fderiv ℝ f) y x‖^2 ≤ ‖x-y‖^4 *
      ∫ t in Ioc (0:ℝ) 1, t^2*‖fderiv ℝ (fderiv ℝ f) (zoom y t x)‖^2 := by
  let L (t : ℝ) := fderiv ℝ (fderiv ℝ f) (zoom y t x)
  have hc : Continuous L := ((hf.fderiv_right (m := ∞) (by simp)).continuous_fderiv
    (by simp)).comp (continuous_const.add (continuous_id.smul continuous_const))
  have hi : Continuous (fun t : ℝ => t • L t (x-y) (x-y)) :=
    continuous_id.smul ((hc.clm_apply continuous_const).clm_apply continuous_const)
  let g (t : ℝ) := t*‖L t‖
  have hh : Continuous (fun t : ℝ => ‖L t‖) :=
    (continuous_norm (E := Plane →L[ℝ] Plane →L[ℝ] E)).comp hc
  have hg : Continuous g := continuous_id.mul hh
  have he (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
      ‖t • L t (x-y) (x-y)‖ ≤ ‖x-y‖^2*g t := by
    rw [norm_smul,Real.norm_of_nonneg ht.1.le]
    refine (mul_le_mul_of_nonneg_left (((L t) (x-y)).le_opNorm _)
      ht.1.le).trans ?_
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      ((L t).le_opNorm _) (norm_nonneg _)) ht.1.le).trans_eq (by unfold g; ring)
  have h₁ : IntegrableOn (fun t => ‖t • L t (x-y) (x-y)‖) (Ioc (0:ℝ) 1) :=
    hi.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h₂ : IntegrableOn g (Ioc (0:ℝ) 1) := hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h := (norm_integral_le_integral_norm _).trans
    (integral_mono_ae h₁ (h₂.const_mul (‖x-y‖^2))
      ((ae_restrict_mem measurableSet_Ioc).mono he))
  rw [integral_const_mul] at h
  rw [formula hf]
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  rw [mul_pow,← pow_mul]
  have hs := unit_square hg
  simp only [g,mul_pow] at hs
  exact mul_le_mul_of_nonneg_left hs (by positivity)

end Taylor

end CNSAV.Domain
