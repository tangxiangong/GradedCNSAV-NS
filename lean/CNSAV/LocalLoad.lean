import CNSAV.Galerkin
import CNSAV.TimeWeightedEnergy
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-! Mean convection and the discrete negative norm used in both
parts of the SAV analysis. A probability measure represents the normalized measure
on a time step. The spatial pairing bounds are explicit inputs. -/
namespace CNSAV.LocalLoad

open MeasureTheory
open scoped RealInnerProductSpace

variable {Ω H V : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The negative norm of a mass representative is the Dirichlet norm of
its Riesz representative in the energy space. -/
noncomputable def negativeNorm (J : H ≃L[ℝ] V) (F : V) : ℝ :=
  ‖J.toContinuousLinearMap.adjoint F‖

/-- The inverse Stokes operator formed from the identification of the
energy and mass spaces. -/
noncomputable def inverseTest (J : H ≃L[ℝ] V) (W : V) : V :=
  J (J.toContinuousLinearMap.adjoint W)

/-- The inverse test solves the stiffness equation for the given mass load. -/
theorem stokes_inverseTest (J : H ≃L[ℝ] V) (W : V) :
    stokesOperator J (inverseTest J W) = W := by
  refine ext_inner_right ℝ fun z => ?_
  rw [test_stokesOperator, inverseTest, J.symm_apply_apply,
    ContinuousLinearMap.adjoint_inner_left]
  change ⟪W, J (J.symm z)⟫ = ⟪W,z⟫
  rw [J.apply_symm_apply]

/-- The squared negative norm coincides with the inverse Stokes
quadratic form used by the combined energy test. -/
theorem negativeNorm_sq (J : H ≃L[ℝ] V) (W : V) :
    (negativeNorm J W)^2 = ⟪W,inverseTest J W⟫ := by
  change _ = ⟪W,J.toContinuousLinearMap (J.toContinuousLinearMap.adjoint W)⟫
  rw [← ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
  rfl

/-- An absolute pairing bound against every Dirichlet test gives the
same bound on the negative norm. -/
theorem negativeNorm_le_of_pairing (J : H ≃L[ℝ] V) (F : V) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ v, |⟪F,v⟫| ≤ a*‖J.symm v‖) : negativeNorm J F ≤ a := by
  let w := J.toContinuousLinearMap.adjoint F
  have hp : ⟪F,J w⟫ = ‖w‖^2 := by
    change ⟪F,J.toContinuousLinearMap w⟫ = _
    rw [← ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
  have hw := h (J w)
  rw [hp, abs_of_nonneg (sq_nonneg _), J.symm_apply_apply] at hw
  change ‖w‖ ≤ a
  rcases eq_or_lt_of_le (norm_nonneg w) with hz | hz
  · rw [← hz]
    exact ha
  · exact le_of_mul_le_mul_right (by simpa only [pow_two] using hw) hz

/-- The mean of bilinear convection is the convection of the mean plus
the mean convection of the mean-zero fluctuation. Both mixed terms integrate
to zero by linearity and normalization of the time-step measure. -/
theorem covariance (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : V →L[ℝ] V →L[ℝ] V) (U : Ω → V) (hU : Integrable U μ)
    (hR : Integrable (fun x => B (U x-(∫ y, U y ∂μ)) (U x-(∫ y, U y ∂μ))) μ) :
    let M := ∫ x, U x ∂μ
    let R := fun x => U x-M
    (∫ x, B (U x) (U x) ∂μ) = B M M + ∫ x, B (R x) (R x) ∂μ := by
  let M := ∫ x, U x ∂μ
  let R := fun x => U x-M
  have hiR : Integrable R μ := hU.sub (integrable_const M)
  have hzero : (∫ x, R x ∂μ) = 0 := by
    dsimp only [R]
    rw [integral_sub hU (integrable_const M)]
    simp [M]
  have hRM : Integrable (fun x => B (R x) M) μ := (B.flip M).integrable_comp hiR
  have hMR : Integrable (fun x => B M (R x)) μ := (B M).integrable_comp hiR
  have h1 : (∫ x, B (R x) M ∂μ) = 0 := by
    change (∫ x, B.flip M (R x) ∂μ) = 0
    rw [(B.flip M).integral_comp_comm hiR, hzero, map_zero]
  have h2 : (∫ x, B M (R x) ∂μ) = 0 := by
    rw [(B M).integral_comp_comm hiR, hzero, map_zero]
  have hsplit (x : Ω) :
      B (U x) (U x) = B M M+B (R x) M+B M (R x)+B (R x) (R x) := by
    have hu : U x = R x+M := by dsimp only [R]; abel
    conv_lhs => rw [hu]
    simp only [map_add, ContinuousLinearMap.add_apply]
    abel
  change _ = B M M + ∫ x, B (R x) (R x) ∂μ
  simp_rw [hsplit]
  have hconst : Integrable (fun _ : Ω => B M M) μ := integrable_const _
  have hfirst : Integrable (fun x => B M M+B (R x) M) μ := hconst.add hRM
  have hsecond : Integrable (fun x => B M M+B (R x) M+B M (R x)) μ := hfirst.add hMR
  have hR' : Integrable (fun x => B (R x) (R x)) μ := hR
  rw [integral_add hsecond hR', integral_add hfirst hMR, integral_add hconst hRM, h1, h2]
  simp

/-- A pointwise estimate passes to the integral mean of a weak load. -/
theorem abs_pair_integral_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → V) (hf : Integrable f μ) (v : V) {M : ℝ}
    (h : ∀ x, |⟪f x,v⟫| ≤ M) : |⟪(∫ x, f x ∂μ),v⟫| ≤ M := by
  let T : V →L[ℝ] ℝ := innerSL ℝ v
  have ht (z : V) : T z = ⟪z,v⟫ := real_inner_comm _ _
  rw [← ht, ← T.integral_comp_comm hf]
  have hi := norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => T (f x))
    (C := M) (Filter.Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs, ht] using h x))
  simpa [Real.norm_eq_abs] using hi

/-- The dual norm controls testing by an arbitrary finite element function. -/
theorem pairing (J : H ≃L[ℝ] V) (F v : V) :
    |⟪F,v⟫| ≤ negativeNorm J F*‖J.symm v‖ := by
  have h := abs_real_inner_le_norm (J.toContinuousLinearMap.adjoint F) (J.symm v)
  rw [ContinuousLinearMap.adjoint_inner_left] at h
  change |⟪F,J (J.symm v)⟫| ≤ _ at h
  rw [J.apply_symm_apply] at h
  exact h

/-- The stiffness contribution to a residual is bounded in the negative
norm by the gradient of the corresponding stage defect. -/
theorem negative_stiffness (J : H ≃L[ℝ] V) (z : V) :
    negativeNorm J (stokesOperator J z) ≤ ‖J.symm z‖ := by
  refine negativeNorm_le_of_pairing J _ (norm_nonneg _) ?_
  intro v
  rw [test_stokesOperator]
  exact abs_real_inner_le_norm _ _

/-- Subadditivity of the discrete negative norm. -/
theorem negative_add (J : H ≃L[ℝ] V) (v w : V) :
    negativeNorm J (v+w) ≤ negativeNorm J v + negativeNorm J w := by
  unfold negativeNorm
  rw [map_add]
  exact norm_add_le _ _

/-- The triangle inequality for differences of two discrete loads. -/
theorem negative_sub (J : H ≃L[ℝ] V) (v w : V) :
    negativeNorm J (v-w) ≤ negativeNorm J v + negativeNorm J w := by
  unfold negativeNorm
  rw [map_sub]
  exact norm_sub_le _ _

/-- Scalar homogeneity for the convection error. -/
theorem negative_smul (J : H ≃L[ℝ] V) (c : ℝ) (v : V) :
    negativeNorm J (c • v)=|c| * negativeNorm J v := by
  rw [negativeNorm,map_smul,norm_smul,Real.norm_eq_abs]
  rfl

/-- The fluctuation term is estimated in the same dual norm as the
remaining residuals. There is no spatial inverse estimate in this step. -/
theorem negative_mean (J : H ≃L[ℝ] V) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Ω → V) (hi : Integrable F μ) {a : ℝ} (ha : 0 ≤ a)
    (bound : ∀ x, negativeNorm J (F x) ≤ a) :
    negativeNorm J (∫ x, F x ∂μ) ≤ a := by
  apply negativeNorm_le_of_pairing J _ ha
  intro v
  apply abs_pair_integral_le μ F hi
  intro x
  exact (pairing J (F x) v).trans (mul_le_mul_of_nonneg_right (bound x) (norm_nonneg _))

end CNSAV.LocalLoad
