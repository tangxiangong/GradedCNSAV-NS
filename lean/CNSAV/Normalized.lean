import CNSAV.ScaleInterpolation
import CNSAV.KIntegral
import CNSAV.PowerScale

/-! Identification of the interpolated norms in the fully discrete
energy proof. The same normalization is used at orders r, 1+r and 2+r. -/

namespace CNSAV.Scale
open Set
open scoped RealInnerProductSpace BigOperators

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
    (J : H ≃L[ℝ] V) {s r ℓ p d c : ℝ}
open Paper

/-- Exact norm relation for the normalized multiplier. -/
theorem norm_fractional (ℓ r : ℝ) (v : V) :
    ‖fractional J ℓ r v‖=Real.sqrt (normal r)*‖power J (ℓ+r) v‖ := by
  rw [fractional,LinearMap.smul_apply,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- The power norm can be recovered by dividing by the positive normalization. -/
theorem norm_power (ℓ : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) (v : V) :
    ‖power J (ℓ+r) v‖=(Real.sqrt (normal r))⁻¹*‖fractional J ℓ r v‖ := by
  rw [norm_fractional,inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (normal_pos hr)).ne']

/-- An inserted positive Stokes image shifts the whole interpolation
couple by two orders. -/
theorem fractional_image (ℓ r : ℝ) (v : V) :
    fractional J ℓ r (stokesOperator J v)=fractional J (ℓ+2) r v := by
  simp only [fractional,LinearMap.smul_apply,image,show ℓ+r+2=ℓ+2+r by ring]

/-- The Stokes image can be transferred between the two slots of the
interpolated inner product. -/
theorem pairing (r : ℝ) (v w : V) :
    ⟪fractional J 1 r v,fractional J 1 r w⟫ =
    ⟪fractional J 0 r v,fractional J 0 r (stokesOperator J w)⟫ := by
  simp only [fractional,LinearMap.smul_apply,real_inner_smul_left,real_inner_smul_right,
    transfer,compose,image,show 1+r+(1+r)=0+r+(0+r+2) by ring]

/-- Cost of the normalization in the two interpolation estimates. -/
noncomputable def scaleCost (r : ℝ) := max 1 (max (normal r) ((normal r)^(1/(1+r))))

/-- All fractional interpolation premises of the high-order energy
estimate from the actual discrete Stokes operator and its K functional. -/
theorem scale {A : ℝ} (hr : r ∈ Ioo (0:ℝ) (1/2)) (hA : scaleCost r ≤ A) :
    PowerScale J (fractional J 1 r) (fractional J 0 r) (1+r) A := by
  have h : r ∈ Ioo (0:ℝ) 1 := ⟨hr.1,by linarith [hr.2]⟩
  have hn := normal_pos h
  have h₁ : 1 < 1+r := by linarith [hr.1]
  have h₂ : 1+r < 3/2 := by linarith [hr.2]
  obtain ⟨ha,hb,hc⟩ : 1 ≤ A ∧ normal r ≤ A ∧ (normal r)^(1/(1+r)) ≤ A :=
    by simpa only [scaleCost,max_le_iff] using hA
  refine ⟨h₁,h₂,ha,pairing J r,?_,?_⟩
  · intro v
    rw [norm_fractional,mul_pow,Real.sq_sqrt hn.le,mul_assoc A]
    exact mul_le_mul hb (upper J h₁ (by linarith) v) (sq_nonneg _) (zero_le_one.trans ha)
  · intro v
    have hh := higher J h₁ v
    rw [show 1+r-1=r by ring] at hh
    rw [norm_fractional,norm_fractional,mul_pow,mul_pow,Real.sq_sqrt hn.le,zero_add,
      Real.mul_rpow hn.le (sq_nonneg _)]
    apply (mul_le_mul_of_nonneg_left hh hn.le).trans
    have he : normal r=(normal r)^(1/(1+r))*(normal r)^(1-1/(1+r)) := by
      rw [← Real.rpow_add hn,show 1/(1+r)+(1-1/(1+r))=1 by ring,Real.rpow_one]
    nth_rw 1 [he]
    rw [mul_assoc,← mul_assoc ((normal r)^(1-1/(1+r))),mul_comm ((normal r)^(1-1/(1+r))),
      mul_assoc _ ((normal r)^(1-1/(1+r))),← mul_assoc]
    gcongr

end CNSAV.Scale
