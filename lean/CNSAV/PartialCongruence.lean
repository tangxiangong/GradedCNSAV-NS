import CNSAV.PartialDerivative

/-! Changing representatives and restricting a distributional equation. -/

namespace CNSAV.FEM
open Set MeasureTheory Filter
open scoped ContDiff

variable {O U : Set Plane} {v : Plane} {f g p q : Plane → ℝ}

/-- Changing representatives on the whole plane preserves the equation. -/
theorem Partial.congr (a : Partial O v f g) (hf : f =ᵐ[volume] p)
    (hg : g =ᵐ[volume] q) : Partial O v p q := by
  intro φ hφ
  rw [← integral_congr_ae (hg.mono fun x h => congrArg (φ x * ·) h),
    ← integral_congr_ae (hf.mono fun x h => congrArg (fderiv ℝ φ x v * ·) h),a φ hφ]

/-- Restriction only requires a.e. equality on the smaller open set.
The derivative of a test function vanishes outside its closed support. -/
theorem Partial.localize (a : Partial O v f g) (ho : IsOpen U) (hu : U ⊆ O)
    (hf : f =ᵐ[volume.restrict U] p) (hg : g =ᵐ[volume.restrict U] q) :
    Partial U v p q := by
  intro φ hφ
  have h₁ : (fun x => φ x*g x) =ᵐ[volume] (fun x => φ x*q x) := by
    filter_upwards [(ae_restrict_iff' ho.measurableSet).mp hg] with x hx
    by_cases h : x ∈ U
    · rw [hx h]
    · have hz : φ x=0 := by
        by_contra he
        exact h (hφ.2.2 (subset_closure he))
      rw [hz,zero_mul,zero_mul]
  have h₂ : (fun x => fderiv ℝ φ x v*f x) =ᵐ[volume] (fun x => fderiv ℝ φ x v*p x) := by
    filter_upwards [(ae_restrict_iff' ho.measurableSet).mp hf] with x hx
    by_cases h : x ∈ U
    · rw [hx h]
    · have hz : fderiv ℝ φ x=0 := by
        by_contra he
        exact h (hφ.2.2 (support_fderiv_subset ℝ he))
      rw [hz,ContinuousLinearMap.zero_apply,zero_mul,zero_mul]
  rw [← integral_congr_ae h₁,← integral_congr_ae h₂,a φ ⟨hφ.1,hφ.2.1,hφ.2.2.trans hu⟩]

end CNSAV.FEM
