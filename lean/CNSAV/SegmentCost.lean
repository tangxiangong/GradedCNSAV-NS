import CNSAV.ZoomMass
import CNSAV.WeakPotential

/-! Control of a scalar increment on the outer half of a straight segment. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {x y z c : Plane} {φ : Plane → ℝ} {f : Plane → Plane}
    {s t a C : ℝ} {p q : Scalar Ω} {u v : Velocity Ω} {B : Radii Ω}

/-- Cauchy–Schwarz over the half interval, written using a single
nonnegative square. -/
theorem half_square {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ t in (1/2:ℝ)..1, g t)^2 ≤ (∫ t in (1/2:ℝ)..1, g t^2) := by
  let m := ∫ t in (1/2:ℝ)..1, g t
  have h := intervalIntegral.integral_mono_on (a := (1/2:ℝ)) (b := 1) (μ := volume)
    (by norm_num) (((continuous_const (y := 2*m)).mul hg |>.sub
      (continuous_const (y := m^2))).intervalIntegrable _ _) ((hg.pow 2).intervalIntegrable _ _)
    (fun t _ => by nlinarith only [sq_nonneg (g t-m)])
  rw [intervalIntegral.integral_sub ((continuous_const.mul hg).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,smul_eq_mul] at h
  unfold m at h
  linarith only [h,sq_nonneg (∫ t in (1/2:ℝ)..1, g t)]

/-- The scalar derivative is the Euclidean pairing with the Cartesian gradient. -/
theorem directional_inner (φ : Plane → ℝ) (x v : Plane) :
    fderiv ℝ φ x v=⟪nabla φ x,v⟫ := by
  rw [scalar_direction]
  simp [PiLp.inner_apply,Fin.sum_univ_two]

/-- Difference between a value and the value at the segment midpoint,
bounded by the squared gradient averaged away from the singular end. -/
theorem segment_cost (hφ : ContDiff ℝ ∞ φ) (hx : x ∈ Ω.region) (hy : y ∈ Ω.region) :
    (φ x-φ (zoom y (1/2) x))^2 ≤ (diam Ω.region)^2*
      ∫ t in Ioc (1/2:ℝ) 1, ‖nabla φ (zoom y t x)‖^2 := by
  let g t := fderiv ℝ φ (zoom y t x) (x-y)
  have hc : Continuous (fun t => zoom y t x) := continuous_const.add
    (continuous_id.smul continuous_const)
  have hg : Continuous g :=
    ((hφ.continuous_fderiv (by simp)).comp hc).clm_apply continuous_const
  have hn : Continuous (nabla φ) :=
    (show ContDiff ℝ ∞ (nabla φ) from (contDiff_piLp _).mpr fun i =>
      (hφ.fderiv_right (by simp)).clm_apply contDiff_const).continuous
  have he : (∫ t in (1/2:ℝ)..1, g t)=φ x-φ (zoom y (1/2) x) := by
    have h (t : ℝ) : HasDerivAt (fun s => φ (zoom y s x)) (g t) t := by
      have hd : HasDerivAt (fun s => zoom y s x) (x-y) t := by
        simpa [zoom] using ((hasDerivAt_id' t).smul_const (x-y)).const_add y
      exact (hφ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hd
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
      (hg.intervalIntegrable _ _)]
    simp [zoom]
  have h : 1/2 ≤ (1:ℝ) := by norm_num
  rw [← he,← intervalIntegral.integral_of_le h,← intervalIntegral.integral_const_mul]
  apply (half_square hg).trans
  apply intervalIntegral.integral_mono_on h ((hg.pow 2).intervalIntegrable _ _)
    ((continuous_const.mul (((hn.comp hc).norm).pow 2)).intervalIntegrable _ _)
  intro t _
  have hd := dist_le_diam_of_mem Ω.bounded hx hy
  rw [dist_eq_norm] at hd
  rw [← mul_pow,← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _) _ 2
  rw [show g t=⟪nabla φ (zoom y t x),x-y⟫ from directional_inner _ _ _,mul_comm]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left hd (norm_nonneg _))

end CNSAV.Domain
