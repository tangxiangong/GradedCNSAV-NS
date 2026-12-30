import CNSAV.WeakCell

/-! Linear combinations of weak derivatives under the cellwise tests. -/

namespace CNSAV.FEM
open Set MeasureTheory Filter Metric
open scoped ContDiff ENNReal Topology RealInnerProductSpace

variable {Ω : Polygon} {n k : ℕ} {h A : ℝ} {mesh : Triangulation Ω n h A}
    {T : Triangle}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Plane → E} {g : Plane → Plane →L[ℝ] E} {φ : Plane → ℝ}
variable {O : Set Plane} {w : Plane → E} {d : Plane → Plane →L[ℝ] E}

/-- Linearity of integration against a compact scalar multiplier. -/
theorem integral_linear (hf : Integrable f) (hw : Integrable w) (a : ℝ)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    (∫ x, φ x • (f x+a • w x))=(∫ x, φ x • f x)+a • ∫ x, φ x • w x := by
  have h₁ := hf.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hφ hc
  have h₂ := hw.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hφ hc
  rw [← integral_smul,← integral_add h₁ (h₂.fun_smul a)]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    simp only [smul_add,smul_comm (φ x) a])

/-- The weak derivative of a linear combination is computed on
the same open set and without a global trace hypothesis. -/
theorem WeakDerivative.combine (a : WeakDerivative O f g) (b : WeakDerivative O w d)
    (hf : Integrable f) (hg : Integrable g) (hw : Integrable w) (hd : Integrable d)
    (c : ℝ) : WeakDerivative O (f+c • w) (g+c • d) := by
  apply weak_iff.mpr
  intro φ hφ v
  have h₁ : Integrable (fun x => g x v) :=
    (ContinuousLinearMap.apply ℝ E v).integrable_comp hg
  have h₂ : Integrable (fun x => d x v) :=
    (ContinuousLinearMap.apply ℝ E v).integrable_comp hd
  have h₃ := (hφ.1.continuous_fderiv (by simp)).clm_apply (continuous_const (y := v))
  simp only [Pi.add_apply,Pi.smul_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply]
  rw [integral_linear h₁ h₂ _ hφ.1.continuous hφ.2.1,
    integral_linear hf hw _ h₃ (hφ.2.1.fderiv_apply ℝ v),
    weak_iff.mp a _ hφ,weak_iff.mp b _ hφ,smul_neg,neg_add]

/-- Zero data are admissible on every element, independently of
the chosen representatives. -/
theorem weak_zero (O : Set Plane) :
    WeakDerivative O (0 : Plane → E) (0 : Plane → Plane →L[ℝ] E) := by
  intro φ _ v
  simp

end CNSAV.FEM
