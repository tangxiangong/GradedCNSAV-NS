import CNSAV.Couples

/-! The multiplicative endpoint estimate for the same quadratic interpolation functional used in the discrete proof. -/

namespace CNSAV.Scale
open Set MeasureTheory Filter

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {r m M d : ℝ} {L : Couple V} {x : V}

private theorem trial_bound (hm : 0 < m) (hM : 0 < M)
    (h₀ : L.key x d ≤ m^2) (h₁ : L.key x d ≤ d^2*M^2) :
    L.key x d ≤ (2*m^2)*(d^2*(M/m)^2/(1+d^2*(M/m)^2)) := by
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_add,mul_one]
  have he : m^2*(d^2*(M/m)^2)=d^2*M^2 := by field_simp
  rw [show 2*m^2*(d^2*(M/m)^2)=d^2*M^2+m^2*(d^2*(M/m)^2) by
    rw [mul_assoc, two_mul, he]]
  exact add_le_add h₁ (mul_le_mul_of_nonneg_right h₀ (by positivity))

private theorem endpoint_integral (hm : 0 < m) (hM : 0 < M) (hr : r ∈ Ioo (0:ℝ) 1) :
    (2*m^2)*(normal r*((M/m)^2)^r)=(Real.sqrt (2*normal r)*m^(1-r)*M^r)^2 := by
  have hh := normal_pos hr
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.rpow_sub hm,Real.rpow_one,
    ← Real.rpow_natCast_mul (by positivity) 2 r, mul_comm ((2:ℕ):ℝ) r,
    Real.rpow_mul_natCast (by positivity), Real.div_rpow hM.le hm.le]
  have := Real.rpow_pos_of_pos hm r
  field_simp

/-- For any nonzero upper-space field with positive endpoint bounds,
integrating the cheaper of the two endpoint trials gives an explicit
order-dependent constant and exactly the complementary powers. -/
theorem Couple.endpoint (hr : r ∈ Ioo (0:ℝ) 1) (hm : 0 < m) (hM : 0 < M)
    (h₀ : ∀ d, L.key x d ≤ m^2) (h₁ : ∀ d, L.key x d ≤ d^2*M^2) :
    L.Budget x r (Real.sqrt (2*normal r)*m^(1-r)*M^r) := by
  have hp : 0 < (M/m)^2 := by positivity
  let F := fun d => (2*m^2)*(weight r d*(d^2*(M/m)^2/(1+d^2*(M/m)^2)))
  have hi : IntegrableOn F (Ioi 0) := (scalar_integrable hr hp).const_mul _
  have h (d : ℝ) (hd : d ∈ Ioi (0:ℝ)) : L.integrand x r d ≤ F d := by
    unfold integrand F
    rw [mul_left_comm (2*m^2)]
    exact mul_le_mul_of_nonneg_left (trial_bound hm hM (h₀ d) (h₁ d)) (weight_nonneg r hd)
  have hu : IntegrableOn (L.integrand x r) (Ioi 0) := by
    apply Integrable.mono' hi (L.measurable x r)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with d hd
    rw [Real.norm_of_nonneg (show 0 ≤ L.integrand x r d from
      mul_nonneg (weight_nonneg r hd) (L.nonneg x d))]
    exact h d hd
  refine ⟨hu,(setIntegral_mono_on hu hi measurableSet_Ioi h).trans_eq ?_⟩
  unfold F
  rw [integral_const_mul,scalar_integral hr hp,endpoint_integral hm hM hr]

end CNSAV.Scale
