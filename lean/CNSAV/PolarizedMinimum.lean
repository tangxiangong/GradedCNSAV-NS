import CNSAV.MinimalTrial

/-! Polarized real interpolation with the same normalization at three successive orders. -/

namespace CNSAV.Scale
open Set
open scoped RealInnerProductSpace BigOperators

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
    (J : H ≃L[ℝ] V) {s r ℓ p d c : ℝ}
open MeasureTheory

/-- Integrability and value of the polarized K inner product.
The left slot uses the same shifted inverse for every order. -/
theorem fractional_polarization (ℓ : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) (v w : V) :
    let F := fun d => weight r d*⟪power J ℓ (v-minimizer J d v),power J ℓ w⟫
    IntegrableOn F (Ioi 0) ∧
      (∫ d in Ioi (0:ℝ), F d)=⟪fractional J ℓ r v,fractional J ℓ r w⟫ := by
  intro F
  let f := fun z d => weight r d*ksq J ℓ d z
  have h (z) : IntegrableOn (f z) (Ioi 0) := k_integrable J ℓ hr z
  have e (z) : (∫ d in Ioi (0:ℝ), f z d)=‖fractional J ℓ r z‖^2 := (fractional_sq J ℓ hr z).symm
  have he : F=fun d => (f (v+w) d-f v d-f w d)/2 := by
    funext d
    dsimp only [F,f]
    rw [minimum_polarization,mul_div_assoc',mul_sub,mul_sub]
  rw [he]
  have h₁ := (h (v+w)).sub' (h v)
  refine ⟨(h₁.sub (h w)).div_const 2,?_⟩
  rw [integral_div,integral_sub h₁ (h w),integral_sub (h (v+w)) (h v),e,e,e,
    map_add,norm_add_sq_real]
  ring

/-- Integrating the commutation of the minimizing resolvent with
the stiffness map proves the order shift in the polarized product. -/
theorem fractional_transfer (ℓ : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) (v w : V) :
    ⟪fractional J ℓ r (stokesOperator J v),fractional J ℓ r w⟫=
      ⟪fractional J (ℓ+1) r v,fractional J (ℓ+1) r w⟫ := by
  rw [← (fractional_polarization J ℓ hr (stokesOperator J v) w).2,
    ← (fractional_polarization J (ℓ+1) hr v w).2]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro d _
  dsimp only
  rw [← commute,← map_sub,lower_pair]

/-- The energy test and the dual load test at order one plus r,
with the exact normalized order two plus r on their right sides. -/
theorem interpolation_test (hr : r ∈ Ioo (0:ℝ) 1) (v f : V) :
    ⟪fractional J 1 r (stokesOperator J v),fractional J 1 r v⟫=‖fractional J 2 r v‖^2 ∧
    ⟪fractional J 1 r f,fractional J 1 r v⟫=
      ⟪fractional J 0 r f,fractional J 0 r (stokesOperator J v)⟫ ∧
    |⟪fractional J 1 r f,fractional J 1 r v⟫| ≤ ‖fractional J 0 r f‖*‖fractional J 2 r v‖ := by
  have h := fractional_transfer J 0 hr v f
  rw [zero_add,real_inner_comm,real_inner_comm (fractional J 1 r f)] at h
  refine ⟨?_,h.symm,?_⟩
  · rw [fractional_transfer J _ hr,one_add_one_eq_two,real_inner_self_eq_norm_sq]
  rw [← h,fractional_image,zero_add]
  exact abs_real_inner_le_norm _ _

end CNSAV.Scale
