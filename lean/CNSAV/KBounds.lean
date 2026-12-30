import CNSAV.MinimalTrial

/-! K-functional estimates for the consecutive orders used in the velocity energy tests. -/

namespace CNSAV.Scale
open Set
open scoped RealInnerProductSpace BigOperators

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
    (J : H ≃L[ℝ] V) {s r ℓ p d c : ℝ}
open MeasureTheory Paper
variable {A t γ : ℝ}

/-- Both components of the minimizing decomposition are controlled
by the square root of the minimum at the given length. -/
theorem trial_components (ℓ d : ℝ) (v : V) :
    ‖power J ℓ (v-minimizer J d v)‖ ≤ Real.sqrt (ksq J ℓ d v) ∧
    d*‖power J (ℓ+1) (minimizer J d v)‖ ≤ Real.sqrt (ksq J ℓ d v) := by
  rw [← attained,trial,← mul_pow]
  exact ⟨Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _)),
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))⟩

/-- The exact normalization in the pointwise K estimate. -/
theorem k_gain (ℓ : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) (hd : 0 < d) (v : V) :
    Real.sqrt (ksq J ℓ d v) ≤ d^r*((Real.sqrt (normal r))⁻¹*‖fractional J ℓ r v‖) := by
  rw [← norm_power J ℓ hr]
  exact Real.sqrt_le_iff.mpr ⟨by positivity,by rw [mul_pow]; exact ksq_upper J ℓ v hr hd⟩

/-- The original discrete Poincaré constant suffices after every
power shift. At lengths at least one the lower norm follows. -/
theorem k_lower (pc : ∀ v : V, ‖v‖ ≤ A*‖J.symm v‖) (ha : 0 ≤ A)
    (ℓ : ℝ) (hd : 1 ≤ d) (v : V) :
    ‖power J ℓ v‖ ≤ (A+1)*Real.sqrt (ksq J ℓ d v) := by
  obtain ⟨h₁,h₂⟩ := trial_components J ℓ d v
  have h := pc (power J ℓ (minimizer J d v))
  rw [← power_one,compose,add_comm 1] at h
  have hm := (le_mul_of_one_le_left (norm_nonneg _) hd).trans h₂
  have he := norm_sub_le_norm_sub_add_norm_sub (power J ℓ v) (power J ℓ (minimizer J d v)) 0
  rw [sub_zero,sub_zero,← map_sub] at he
  linarith only [he,h,h₁,mul_le_mul_of_nonneg_left hm ha]

/-- The two contributions of the minimizing trial in the estimate
of an intermediate norm. The lower power is ℓ minus one. -/
theorem balance_trial (ℓ : ℝ) (hd : 0 < d) (v : V) :
    ‖power J ℓ v‖^2 ≤ (‖power J ℓ v‖+d⁻¹*‖power J (ℓ-1) v‖)*Real.sqrt (ksq J ℓ d v) := by
  let z := minimizer J d v
  obtain ⟨h₁,h₂⟩ := trial_components J ℓ d v
  have h : ⟪power J ℓ z,power J ℓ v⟫=⟪power J (ℓ+1) z,power J (ℓ-1) v⟫ := by
    rw [← sub_add_cancel ℓ 1,← lower_pair,sub_add_cancel,image,show ℓ-1+2=ℓ+1 by ring]
  have he := (real_inner_le_norm (power J ℓ (v-z)) (power J ℓ v)).trans
    (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
  rw [map_sub,inner_sub_left,h,real_inner_self_eq_norm_sq] at he
  have hi := (real_inner_le_norm (power J (ℓ+1) z) (power J (ℓ-1) v)).trans
    (mul_le_mul_of_nonneg_right ((le_inv_mul_iff₀ hd).mpr h₂) (norm_nonneg _))
  linarith only [he,hi]

end CNSAV.Scale
