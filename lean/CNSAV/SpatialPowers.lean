import CNSAV.SpaceClosure

/-! Parabolic scalings in the spatial comparison. The velocity interpolation
exponent is ε and the integrable time exponent is ε/2. -/

namespace CNSAV.Spatial
open MeasureTheory Set Filter
open scoped RealInnerProductSpace

variable {η ε t s b T h K C R Λ δ M A B : ℝ}

/-- Common rate at positive times for the initial and RT projection errors. -/
noncomputable def layer (ε h t : ℝ) := h^(2-2*ε)*t^(ε-1)

/-- Normalize two powers to the same right endpoint. -/
theorem complementary {x : ℝ} (hx : 0 ≤ x) (ε : ℝ) :
    x^(1-ε)*x^ε=x := by
  rcases hx.eq_or_lt with h|h
  · subst x
    by_cases he : ε=0
    · simp [he]
    rw [Real.zero_rpow he,mul_zero]
  rw [← Real.rpow_add h,sub_add_cancel,Real.rpow_one]

/-- Interpolate a bounded error and its estimate of order two. -/
theorem layer_of_min {x : ℝ} (ht : 0 < t) (hh : 0 < h) (he : 0 < ε) (he' : ε < 1)
    (hx : 0 ≤ x) (h₁ : x ≤ C) (h₂ : t*x ≤ C*h^2) : x ≤ C*layer ε h t := by
  have hc := hx.trans h₁
  have h₃ : x ≤ C*(h^2/t) := by
    rw [← mul_div_assoc,le_div_iff₀ ht,mul_comm]; exact h₂
  have hp := Real.rpow_le_rpow hx h₃ (sub_nonneg.mpr he'.le)
  have hq := Real.rpow_le_rpow hx h₁ he.le
  have hr := mul_le_mul hp hq (by positivity) (by positivity)
  rw [complementary hx,Real.mul_rpow hc (by positivity),mul_right_comm,complementary hc,
    Real.div_rpow (sq_nonneg _) ht.le,← Real.rpow_natCast_mul hh.le] at hr
  convert hr using 1
  rw [layer,show ε-1= -(1-ε) by ring,Real.rpow_neg ht.le,div_eq_mul_inv]
  push_cast
  ring_nf

/-- Interpolation of a full power of time with a half power.
The first estimate may carry an additional spatial factor h². -/
theorem mixed_powers {x y : ℝ} (ht : 0 < t) (hh : 0 < h) (he : 0 < ε)
    (he' : ε < 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h₁ : t*x ≤ A*h^2) (h₂ : Real.sqrt t*y ≤ B) :
    x^(1-ε)*y^ε ≤ A^(1-ε)*B^ε*h^(2-2*ε)*t^(ε/2-1) := by
  have hA := nonneg_of_mul_nonneg_left ((mul_nonneg ht.le hx).trans h₁) (sq_pos_of_pos hh)
  have hB := (mul_nonneg (Real.sqrt_nonneg _) hy).trans h₂
  have h₃ := (le_div_iff₀ ht).mpr ((mul_comm _ _).le.trans h₁)
  have h₄ := (le_div_iff₀ (Real.sqrt_pos.mpr ht)).mpr ((mul_comm _ _).le.trans h₂)
  have h₅ := mul_le_mul (Real.rpow_le_rpow hx h₃ (sub_nonneg.mpr he'.le))
    (Real.rpow_le_rpow hy h₄ he.le) (by positivity) (by positivity)
  apply h₅.trans_eq
  rw [Real.div_rpow (by positivity) ht.le,Real.div_rpow hB (by positivity),
    Real.mul_rpow hA (sq_nonneg _),← Real.rpow_natCast_mul hh.le,Real.sqrt_eq_rpow,
    ← Real.rpow_mul ht.le,div_mul_div_comm,← Real.rpow_add ht,
    show 1-ε+(1:ℝ)/2*ε= -(ε/2-1) by ring,Real.rpow_neg ht.le,div_inv_eq_mul]
  push_cast
  ring_nf

/-- Interpolate a mass and weighted supremum bound in an Lq norm
with parameter ε=1-2/q. -/
theorem lp_power {x y z : ℝ} (ht : 0 < t) (he : 0 < ε) (he' : ε < 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h₁ : x ≤ A) (h₂ : Real.sqrt t*y ≤ B)
    (hz : z ≤ x^(1-ε)*y^ε) : t^(ε/2)*z ≤ A^(1-ε)*B^ε := by
  have ha := hx.trans h₁
  have h := mul_le_mul (Real.rpow_le_rpow hx h₁ (sub_nonneg.mpr he'.le))
    (Real.rpow_le_rpow (by positivity) h₂ he.le) (by positivity) (by positivity)
  rw [Real.mul_rpow (Real.sqrt_nonneg _) hy,Real.sqrt_eq_rpow,← Real.rpow_mul ht.le,
    show (1:ℝ)/2*ε=ε/2 by ring,mul_left_comm] at h
  exact (mul_le_mul_of_nonneg_left hz (by positivity)).trans h

/-- The complementary finite exponent for the advecting field combines
with the gradient weight to give the second beta singularity. -/
theorem force_power {x y : ℝ} (ht : 0 < t) (hy : 0 ≤ y)
    (h₁ : t^((1-ε)/2)*x ≤ A) (h₂ : Real.sqrt t*y ≤ B) (hA : 0 ≤ A) :
    x*y ≤ A*B*t^(ε/2-1) := by
  have h := mul_le_mul h₁ h₂ (by positivity) hA
  rw [mul_mul_mul_comm,Real.sqrt_eq_rpow,← Real.rpow_add ht,
    show (1-ε)/2+(1:ℝ)/2= -(ε/2-1) by ring,Real.rpow_neg ht.le,
    inv_mul_le_iff₀ (by positivity),mul_comm (t^_)] at h
  exact h

/-- Consistency of the projection error with the nonlinear kernel. -/
theorem layer_shift (ht : 0 < t) (ε h : ℝ) :
    t^(-(ε/2))*layer ε h t = h^(2-2*ε)*t^(ε/2-1) := by
  rw [layer,mul_left_comm,← Real.rpow_add ht,show -(ε/2)+(ε-1)=ε/2-1 by ring]

end CNSAV.Spatial
