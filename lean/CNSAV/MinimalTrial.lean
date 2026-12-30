import CNSAV.Normalized

/-! Variational characterization of the minimizer and a common shifted inverse at all orders. -/

namespace CNSAV.Scale
open Set
open scoped RealInnerProductSpace BigOperators

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
    (J : H ≃L[ℝ] V) {s r ℓ p d c : ℝ}

/-- A stiffness image in either input raises both orders by one. -/
theorem lower_pair (ℓ : ℝ) (v w : V) :
    ⟪power J ℓ (stokesOperator J v),power J ℓ w⟫=
      ⟪power J (ℓ+1) v,power J (ℓ+1) w⟫ := by
  rw [image,transfer,compose,transfer,compose,show ℓ+2+ℓ=ℓ+1+(ℓ+1) by ring]

/-- The trial value equals the minimum exactly at the common
resolvent. Every coordinate of its excess is nonnegative. -/
theorem trial_minimum_iff (ℓ d : ℝ) (v z : V) :
    trial J ℓ d v z=ksq J ℓ d v ↔ z=minimizer J d v := by
  refine ⟨fun h => ?_,fun h => h.symm ▸ attained J ℓ d v⟩
  rw [trial_eq,add_eq_left] at h
  apply (modes J).repr.injective
  ext i
  have he := eig_pos J i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by
    have := eig_pos J j
    positivity)).mp h i (Finset.mem_univ i)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hi).resolve_left (by positivity)))

/-- Variational equation at order ℓ. The same coefficient d²
multiplies the upper pairing for every choice of lower order. -/
theorem minimum_weak (ℓ d : ℝ) (v w : V) :
    ⟪power J ℓ (v-minimizer J d v),power J ℓ w⟫=
      d^2*⟪power J (ℓ+1) (minimizer J d v),power J (ℓ+1) w⟫ := by
  have h : minimizer J d v+(d^2*1) • stokesOperator J (minimizer J d v)=v := min_eq J d v
  rw [mul_one,add_comm,← eq_sub_iff_add_eq] at h
  rw [← h,map_smul,real_inner_smul_left,lower_pair]

/-- The shifted Stokes equation characterizes the minimum even
without a separate nonzero assumption on the length or vector. -/
theorem minimum_shift_iff (ℓ d : ℝ) (v z : V) :
    trial J ℓ d v z=ksq J ℓ d v ↔ stokesShift J 1 (d^2) z=v := by
  rw [trial_minimum_iff]
  exact ⟨fun h => h.symm ▸ min_eq J d v,fun h =>
    stokesShift_injective J (sq_nonneg _) zero_le_one (h.trans (min_eq J d v).symm)⟩

/-- The residual of the common resolvent is symmetric in every
lower-order pairing, before integration over the length. -/
theorem residual_symm (ℓ d : ℝ) (v w : V) :
    ⟪power J ℓ (v-minimizer J d v),power J ℓ w⟫=
      ⟪power J ℓ (w-minimizer J d w),power J ℓ v⟫ := by
  rw [inner_repr J,inner_repr J (power J ℓ (w-minimizer J d w))]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [repr_power,map_sub,PiLp.sub_apply,repr_min,div_eq_mul_inv]
  ring

/-- Polarize the minimum before taking its weighted integral. -/
theorem minimum_polarization (ℓ d : ℝ) (v w : V) :
    ⟪power J ℓ (v-minimizer J d v),power J ℓ w⟫=
      (ksq J ℓ d (v+w)-ksq J ℓ d v-ksq J ℓ d w)/2 := by
  simp only [minimum_inner,map_add,add_sub_add_comm,inner_add_left,inner_add_right]
  rw [residual_symm J ℓ d w v]
  ring

end CNSAV.Scale
