import CNSAV.SimplexDerivative
import CNSAV.TransportTest

/-! Zero-trace derivatives on any affine triangle with either orientation. -/

namespace CNSAV.FEM
open Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology
variable {i j m n : ℕ} {x y a b : ℝ} {φ ψ : Plane → ℝ} {T : Triangle}

/-- The physical pullback of the scalar reference function. -/
noncomputable def Triangle.transport (T : Triangle) (φ : Plane → ℝ) := φ ∘ T.change.symm

/-- Smoothness before restricting the polynomial to the triangle. -/
theorem Triangle.transport_smooth (T : Triangle) (hf : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (T.transport φ) := hf.comp T.inverse_smooth

/-- Composition with the element map recovers the reference function. -/
@[simp] theorem Triangle.transport_map (T : Triangle) (φ : Plane → ℝ) (x : Plane) :
    T.transport φ (T.map x)=φ x := congrArg φ (T.change.symm_apply_apply x)

/-- Differential of an affine pullback acting on any physical vector. -/
theorem Triangle.transport_derivative (T : Triangle) (hf : ContDiff ℝ ∞ φ) (x w : Plane) :
    fderiv ℝ (T.transport φ) (T.map x) w=fderiv ℝ φ x (T.frame.symm w) := by
  have h := T.test_derivative hf x (T.frame.symm w)
  rwa [T.frame.apply_symm_apply] at h

/-- Change of variables in the integral of a directional derivative. -/
theorem Triangle.derivative_integral (T : Triangle) (hf : ContDiff ℝ ∞ φ)
    (hz : EdgeZero (φ ∘ T.map)) (w : Plane) :
    (∫ x in interior T.cell, fderiv ℝ φ x w)=0 := by
  have hm : ContDiff ℝ ∞ T.map := T.frame.toContinuousLinearMap.contDiff.add contDiff_const
  have he (x) : fderiv ℝ (φ ∘ T.map) x (T.frame.symm w)=fderiv ℝ φ (T.map x) w := by
    rw [((hf.differentiable (by simp) _).hasFDerivAt.comp x (T.derivative x)).fderiv,
      ContinuousLinearMap.comp_apply]
    exact congrArg _ (T.frame.apply_symm_apply _)
  rw [T.cell_integral]
  simp_rw [← he,simplex_zero (hf.comp hm) hz,smul_zero]

/-- Integration by parts with a zero-boundary polynomial and an
arbitrary smooth factor, including factors nonzero on the edges. -/
theorem Triangle.bubble_parts (T : Triangle) (hf : ContDiff ℝ ∞ φ) (hz : EdgeZero φ)
    (hg : ContDiff ℝ ∞ ψ) (w : Plane) :
    (∫ z in interior T.cell, ψ z*fderiv ℝ (T.transport φ) z w)=
      -(∫ z in interior T.cell, fderiv ℝ ψ z w*T.transport φ z) := by
  have hp := T.transport_smooth hf
  have h₀ : EdgeZero ((ψ*T.transport φ) ∘ T.map) := by
    intro i x
    simp only [Function.comp_apply,Pi.mul_apply,T.transport_map,(hz i x).1,(hz i x).2,mul_zero]
    exact ⟨trivial,trivial⟩
  have h := T.derivative_integral (φ := ψ*T.transport φ) (hg.mul hp) h₀ w
  have hi {f : Plane → ℝ} (hf : Continuous f) : IntegrableOn f (interior T.cell) :=
    (hf.continuousOn.integrableOn_compact T.compact).mono_set interior_subset
  have hd {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) :
      Continuous (fun z => fderiv ℝ f z w) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  simp only [fderiv_mul (hg.differentiable (by simp) _) (hp.differentiable (by simp) _),
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul] at h
  rw [integral_add (hi (hg.continuous.mul (hd hp))) (hi (hp.continuous.mul (hd hg)))] at h
  simp_rw [mul_comm (fderiv ℝ ψ _ w)]
  exact eq_neg_of_add_eq_zero_left h

end CNSAV.FEM
