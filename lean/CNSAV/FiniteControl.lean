import CNSAV.PolynomialFields

/-! Norm comparison for two linear images of finite-dimensional data. -/

namespace CNSAV.FEM
open Set MeasureTheory Filter Metric
open scoped ContDiff ENNReal Topology RealInnerProductSpace


variable {E V W : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- If the second linear map vanishes on the kernel of the first
then its norm is controlled by the norm of the first. Only the
finite-dimensional range of the first map needs a topology. -/
theorem finite_control (B : E →ₗ[ℝ] V) (L : E →ₗ[ℝ] W) (h : ∀ x, B x=0 → L x=0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x, ‖L x‖ ≤ C*‖B x‖ := by
  obtain ⟨g,hg⟩ := B.rangeRestrict.exists_rightInverse_of_surjective B.range_rangeRestrict
  let S := (L.comp g).toContinuousLinearMap
  refine ⟨max 1 ‖S‖,le_max_left _ _,fun x => ?_⟩
  have he : B.rangeRestrict (g (B.rangeRestrict x))=B.rangeRestrict x :=
    DFunLike.congr_fun hg _
  have hx := h (x-g (B.rangeRestrict x)) (by
    rw [map_sub,sub_eq_zero]
    exact congrArg Subtype.val he.symm)
  rw [map_sub,sub_eq_zero] at hx
  rw [hx]
  exact (S.le_opNorm (B.rangeRestrict x)).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

end CNSAV.FEM
