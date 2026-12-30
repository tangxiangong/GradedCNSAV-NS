import CNSAV.KBounds

/-! Mesh-independent interpolation inequalities in the unscaled and the normalized norms. -/

namespace CNSAV.Scale
open Set
open scoped RealInnerProductSpace BigOperators

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
    (J : H ≃L[ℝ] V) {s r ℓ p d c : ℝ}
open MeasureTheory Paper
variable {A t γ : ℝ}

/-- The upper interpolation estimate with the normalization
coming from the actual K integral. -/
theorem fraction_between (ℓ : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) (v : V) :
    ‖fractional J ℓ r v‖ ≤
      Real.sqrt (normal r)*‖power J ℓ v‖^(1-r)*‖power J (ℓ+1) v‖^r := by
  have h := convex J ℓ (ℓ+1) (sub_pos.mpr hr.2) hr.1 (sub_add_cancel _ _) v
  rw [show (1-r)*ℓ+r*(ℓ+1)=ℓ+r by ring] at h
  rw [norm_fractional,mul_assoc]
  exact mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)

/-- The lower integer order at the balancing exponent. This includes
both ℓ=1 and ℓ=2 with the same mesh-independent constant. -/
theorem integer_between (ℓ : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) (v : V) :
    ‖power J ℓ v‖ ≤ ‖power J (ℓ-1) v‖^(1-1/(1+r))*
      ((Real.sqrt (normal r))⁻¹*‖fractional J ℓ r v‖)^(1/(1+r)) := by
  have hp : 1 < 1+r := lt_add_of_pos_right _ hr.1
  have ht := zero_lt_one.trans hp
  have h := convex J (ℓ-1) (ℓ+r) (sub_pos.mpr ((div_lt_one ht).mpr hp))
    (one_div_pos.mpr ht) (sub_add_cancel _ _) v
  rwa [show (1-1/(1+r))*(ℓ-1)+1/(1+r)*(ℓ+r)=ℓ by field_simp;ring,norm_power J ℓ hr] at h

/-- Time-weighted gradient with a single constant at order 1+r.
The right side has no dependence on the mesh or the time partition. -/
theorem gradient_young (hr : r ∈ Ioo (0:ℝ) 1) (ht : 0 < t) (v : V) :
    t*‖J.symm v‖^2 ≤ ‖v‖^2+(normal r)⁻¹*(t^(1+r)*‖fractional J 1 r v‖^2) := by
  have hp : 1 < 1+r := lt_add_of_pos_right _ hr.1
  have he := zero_lt_one.trans hp
  have a := sub_pos.mpr ((div_lt_one he).mpr hp)
  have b := one_div_pos.mpr he
  have h := convex_sq J 0 (1+r) a b (sub_add_cancel _ _) v
  rw [mul_zero,zero_add,one_div_mul_cancel he.ne',power_one,power_zero] at h
  have h₁ := sq_nonneg ‖v‖
  have h₂ : 0 ≤ t^(1+r)*‖power J (1+r) v‖^2 := by positivity
  have hy := Real.geom_mean_le_arith_mean2_weighted a.le b.le h₁ h₂ (sub_add_cancel _ _)
  have hy' := hy.trans (add_le_add (mul_le_of_le_one_left h₁ (by linarith))
    (mul_le_of_le_one_left h₂ (by linarith)))
  rw [Real.mul_rpow (by positivity) (sq_nonneg _),← Real.rpow_mul ht.le,
    mul_one_div_cancel he.ne',Real.rpow_one,mul_left_comm] at hy'
  apply (mul_le_mul_of_nonneg_left h ht.le).trans
  apply hy'.trans_eq
  rw [norm_fractional,mul_pow,Real.sq_sqrt (normal_pos hr).le,
    mul_left_comm (t^(1+r)),inv_mul_cancel_left₀ (normal_pos hr).ne']

/-- High test with an arbitrary absorption coefficient, in the
specific norms of the interpolation integral at orders 1+r and 2+r. -/
theorem high_young (hr : r ∈ Ioo (0:ℝ) 1) (ht : 0 < t) (hg : 0 < γ) (v : V) :
    t^r*‖fractional J 1 r v‖^2 ≤ γ*t^(1+r)*‖fractional J 2 r v‖^2+
      youngCoeff (1/(1+r)) (normal r) (γ*normal r)*‖J.symm v‖^2 := by
  have hn := normal_pos hr
  have hp : 1 < 1+r := lt_add_of_pos_right _ hr.1
  have he := zero_lt_one.trans hp
  have hy := scaled_young (r := 1/(1+r)) (C := normal r) (δ := γ*normal r)
    (sq_nonneg ‖J.symm v‖) (show 0 ≤ t^(1+r)*‖power J (2+r) v‖^2 by positivity)
    (one_div_pos.mpr he) ((div_lt_one he).mpr hp) hn.le (mul_pos hg hn)
  rw [Real.mul_rpow (by positivity) (sq_nonneg _),← Real.rpow_mul ht.le,
    show (1+r)*(1-1/(1+r))=r by field_simp;ring] at hy
  have h := higher J hp v
  rw [image,show 1+r-1+2=2+r by ring] at h
  rw [norm_fractional,norm_fractional,mul_pow,mul_pow,Real.sq_sqrt hn.le]
  linarith only [hy,mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ t^r*normal r)]

end CNSAV.Scale
