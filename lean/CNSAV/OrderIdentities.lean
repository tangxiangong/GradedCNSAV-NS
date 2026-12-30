import CNSAV.Normalized
import CNSAV.LocalLoad
import CNSAV.PaperData

/-! Physical norm identities from the inverse Stokes solve through the third derivative. -/

namespace CNSAV.Scale
open Set
open scoped RealInnerProductSpace BigOperators

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
    (J : H ≃L[ℝ] V) {s r ℓ p d c : ℝ}
open LocalLoad Paper MeasureTheory

/-- The third-order norm is the energy norm of the discrete stiffness. -/
theorem power_three (v : V) : ‖power J 3 v‖=‖J.symm (stokesOperator J v)‖ := by
  rw [← power_one,image,show (1:ℝ)+2=3 by norm_num]

/-- The inverse used in the energy proof is the inverse obtained
from the adjoint of the energy-to-mass identification. -/
theorem inverse_stokes (v : V) : (stokes J).symm v=inverseTest J v := by
  apply (stokes J).injective
  rw [LinearEquiv.apply_symm_apply,stokes_apply,stokes_inverseTest]

/-- The energy norm of the inverse load equals the dual norm,
including on a zero-dimensional kernel. -/
theorem inverse_gradient (v : V) : ‖J.symm ((stokes J).symm v)‖=negativeNorm J v := by
  rw [inverse_stokes,inverseTest,J.symm_apply_apply]
  rfl

/-- Exact dual norm of a discrete stiffness load. -/
theorem stiffness_dual (v : V) : negativeNorm J (stokesOperator J v)=‖J.symm v‖ := by
  rw [← inverse_gradient,← stokes_apply,LinearEquiv.symm_apply_apply]

/-- The order minus one spectral norm equals the dual norm and
the square root of the inverse quadratic form. -/
theorem power_negative (v : V) :
    ‖power J (-1) v‖=negativeNorm J v ∧
    negativeNorm J v=Real.sqrt (TimeWeightedEnergy.negSq (stokes J) v) := by
  have hs : ‖power J (-1) v‖=‖J.symm ((stokes J).symm v)‖ := by
    conv => lhs; rw [← (stokes J).apply_symm_apply v]
    rw [stokes_apply,image,show (-1:ℝ)+2=1 by norm_num,power_one]
  refine ⟨hs.trans (inverse_gradient J v),?_⟩
  rw [TimeWeightedEnergy.negSq,inverse_stokes,← negativeNorm_sq,negativeNorm,Real.sqrt_sq (norm_nonneg _)]

/-- The exact supremum over all nonzero energy tests, with the
real empty supremum convention if the kernel is trivial. -/
theorem negative_sup (v : V) :
    negativeNorm J v=sSup {a : ℝ | ∃ w : V, w ≠ 0 ∧ a=⟪v,w⟫/‖J.symm w‖} := by
  let S : Set ℝ := {a : ℝ | ∃ w : V, w ≠ 0 ∧ a=⟪v,w⟫/‖J.symm w‖}
  have hu : negativeNorm J v ∈ upperBounds S := by
    rintro _ ⟨w,hw,rfl⟩
    exact (div_le_iff₀ (norm_pos_iff.mpr ((map_ne_zero_iff J.symm J.symm.injective).mpr hw))).mpr
      ((le_abs_self _).trans (LocalLoad.pairing J v w))
  by_cases hv : v=0
  · subst v
    by_cases he : S.Nonempty
    · obtain ⟨_,w,hw,_⟩ := he
      exact (IsGreatest.csSup_eq (show IsGreatest S (negativeNorm J 0) from
        ⟨⟨w,hw,by simp [negativeNorm]⟩,hu⟩)).symm
    change negativeNorm J 0=sSup S
    rw [Set.not_nonempty_iff_eq_empty.mp he,Real.sSup_empty]
    simp [negativeNorm]
  have hn := (map_ne_zero_iff (stokes J).symm (stokes J).symm.injective).mpr hv
  have hp := norm_pos_iff.mpr ((map_ne_zero_iff J.symm J.symm.injective).mpr hn)
  refine (IsGreatest.csSup_eq (show IsGreatest S (negativeNorm J v) from
    ⟨⟨(stokes J).symm v,hn,?_⟩,hu⟩)).symm
  rw [eq_div_iff hp.ne',inverse_gradient,inverse_stokes,← negativeNorm_sq,sq]

end CNSAV.Scale
