import CNSAV.MorreyBound

/-! Summing the pointwise differences of the smoothed fields at scales shrinking by a fixed ratio. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace Upper
variable {r s d M C : ℝ} {p t : Plane} {k : Plane → ℝ} {x y : Whole Plane}
variable {a b c P D : ℝ} {G : Whole Tensor}
variable {q : ℝ}

/-- Two scales are compared via the same double average. The loss
in the derivative estimate is recovered by multiplication by the radius. -/
theorem step_bound (hq : 0 < q) (hs : 0 < s)
    (h : ∀ d : ℝ, 0 < d → ∀ t, ‖fderiv ℝ (convolve (scaledDensity d) x) t‖ ≤ d^(r-1)*D)
    (t : Plane) :
    ‖convolve (scaledDensity (s*q)) x t-convolve (scaledDensity s) x t‖ ≤
      (q^(r-1)+q)*D*s^r := by
  have hu := mul_pos hs hq
  have a := scaled_density hs
  have b := scaled_density hu
  have h₁ := a.offset (b.smoothing x) (h _ hu) t
  have h₂ := b.offset (a.smoothing x) (h _ hs) t
  rw [a.toKernel.interchange b.toKernel] at h₁
  rw [norm_sub_rev] at h₂
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
  rw [Real.mul_rpow hs.le hq.le,Real.rpow_sub_one hs.ne']
  field_simp

/-- The convergent geometric sum yields a bound independent of the
number of scales. The constant is expressed at the initial scale one. -/
theorem series_bound (hr : 0 < r) (hq : q ∈ Ioo (0:ℝ) 1) (hd : 0 ≤ D)
    (h : ∀ d : ℝ, 0 < d → ∀ t, ‖fderiv ℝ (convolve (scaledDensity d) x) t‖ ≤ d^(r-1)*D)
    (n : ℕ) (t : Plane) :
    ‖convolve (scaledDensity (q^n)) x t‖ ≤
      ‖convolve (scaledDensity 1) x t‖+((q^(r-1)+q)/(1-q^r))*D := by
  let L := (q^(r-1)+q)/(1-q^r)
  have hp := hq.1
  have ht : 0 < 1-q^r := sub_pos.mpr (Real.rpow_lt_one hp.le hq.2 hr)
  have hl : 0 ≤ L := div_nonneg (by positivity) ht.le
  have he : L*(1-q^r) = q^(r-1)+q := div_mul_cancel₀ _ ht.ne'
  let F (d : ℝ) := ‖convolve (scaledDensity d) x t‖+L*D*d^r
  have hi (n : ℕ) : F (q^n) ≤ F 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      apply le_trans _ ih
      unfold F
      rw [pow_succ,Real.mul_rpow (by positivity) hp.le]
      have hb := (norm_sub_norm_le _ _).trans (step_bound hp (pow_pos hp n) h t)
      rw [← he] at hb
      linarith only [hb]
  have hf := hi n
  simp only [F,Real.one_rpow,mul_one] at hf
  exact (le_add_of_nonneg_right (by positivity)).trans hf

end Upper

end CNSAV.Domain
