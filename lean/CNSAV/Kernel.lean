import Mathlib.Probability.Distributions.Beta
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Exact integral kernels in the nonlinear spatial estimate. We
specialize the scaled beta identity to real powers and use the real
gamma integral for the exponentially damped kernel. -/

namespace CNSAV.Spatial
open MeasureTheory Set Filter
open scoped RealInnerProductSpace

variable {η ε t s b T h K C R Λ δ M A B : ℝ}

/-- The two endpoint singularities in the consistency integral. -/
noncomputable def betaKernel (η t s : ℝ) := s^(η-1)*(t-s)^(η-1)

/-- The singularity at the observation time with exponential damping. -/
noncomputable def dampedKernel (η Λ t s : ℝ) := (t-s)^(η-1)*Real.exp (-(Λ*(t-s)))

/-- The beta integral on a finite interval, with the actual observation
time in the power. Integrability at both endpoints is part of the result. -/
theorem beta_integral (he : 0 < η) (ht : 0 < t) :
    IntegrableOn (betaKernel η t) (Ioo 0 t) ∧
    (∫ s in Ioo 0 t, betaKernel η t s) = t^(2*η-1)*ProbabilityTheory.beta η η := by
  have eq : (∫ s in Ioo 0 t, betaKernel η t s) =
      t^(2*η-1)*ProbabilityTheory.beta η η := by
    have h := Complex.betaIntegral_scaled (η : ℂ) (η : ℂ) ht
    rw [intervalIntegral.integral_of_le ht.le,integral_Ioc_eq_integral_Ioo,
      Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simpa) (by simpa),
      ← Complex.ofReal_add,Complex.Gamma_ofReal,Complex.Gamma_ofReal] at h
    rw [← Complex.ofReal_inj,← integral_complex_ofReal]
    refine (setIntegral_congr_fun measurableSet_Ioo ?_).trans (h.trans ?_)
    · intro s hs
      dsimp only [betaKernel]
      rw [Complex.ofReal_mul,Complex.ofReal_cpow hs.1.le,
        Complex.ofReal_cpow (sub_nonneg.mpr hs.2.le)]
      push_cast
      rfl
    · rw [ProbabilityTheory.beta,two_mul,Complex.ofReal_mul,Complex.ofReal_cpow ht.le]
      push_cast
      rfl
  refine ⟨?_,eq⟩
  by_contra hn
  have hp := ProbabilityTheory.beta_pos he he
  exact (show (0:ℝ) < t^(2*η-1)*ProbabilityTheory.beta η η by positivity).ne
    ((integral_undef hn).symm.trans eq)

/-- A finite damped tail is bounded by the gamma integral on the
positive ray, uniformly over the observation times. -/
theorem damped_integral (he : 0 < η) (hl : 0 < Λ) (ht : 0 < t) :
    IntegrableOn (dampedKernel η Λ t) (Ioo 0 t) ∧
    (∫ s in Ioo 0 t, dampedKernel η Λ t s) ≤ (1/Λ)^η*Real.Gamma η := by
  let f := fun x : ℝ => x^(η-1)*Real.exp (-(Λ*x))
  have eq : (∫ x in Ioi 0, f x) = (1/Λ)^η*Real.Gamma η :=
    Real.integral_rpow_mul_exp_neg_mul_Ioi he hl
  have hi : IntegrableOn f (Ioi 0) := by
    by_contra hn
    exact (show (0:ℝ) < (1/Λ)^η*Real.Gamma η by positivity).ne
      ((integral_undef hn).symm.trans eq)
  have h₁ : IntervalIntegrable f volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr
      (hi.mono_set Ioc_subset_Ioi_self)
  have h₂ : IntervalIntegrable (dampedKernel η Λ t) volume 0 t := by
    simpa only [sub_zero,sub_self,dampedKernel,f] using
      (h₁.comp_sub_left t).symm
  refine ⟨(integrableOn_Ioc_iff_integrableOn_Ioo).mp
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp h₂),?_⟩
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le ht.le]
  change (∫ s in (0:ℝ)..t, f (t-s)) ≤ _
  rw [intervalIntegral.integral_comp_sub_left f t,sub_self,sub_zero,
    intervalIntegral.integral_of_le ht.le,← eq]
  apply setIntegral_mono_set hi _ (Eventually.of_forall (fun _ h => h.1))
  apply ae_restrict_of_forall_mem measurableSet_Ioi
  intro s hs
  have hs' : 0 < s := hs
  change 0 ≤ s^(η-1)*Real.exp (-(Λ*s))
  positivity

/-- Fundamental theorem estimate with possible singularities at both
endpoints. The pointwise derivative need only exist in the interior. -/
theorem interior_estimate {v w : ℝ → ℝ} (ht : 0 < t)
    (cont : ContinuousOn v (Icc 0 t)) (bound : IntegrableOn w (Ioo 0 t))
    (derivBound : ∀ s ∈ Ioo 0 t, ∃ y : ℝ, HasDerivAt v y s ∧ |y| ≤ w s) :
    |v t-v 0| ≤ ∫ s in Ioo 0 t, w s := by
  have hd (s) (hs : s ∈ Ioo 0 t) : HasDerivAt v (deriv v s) s ∧ ‖deriv v s‖ ≤ w s := by
    obtain ⟨y,hy,hw⟩ := derivBound s hs
    rw [hy.deriv,Real.norm_eq_abs]
    exact ⟨hy,hw⟩
  have h := ae_restrict_of_forall_mem (μ := volume) measurableSet_Ioo (fun s hs => (hd s hs).2)
  have hi : IntegrableOn (deriv v) (Ioo 0 t) :=
    bound.mono' (measurable_deriv v).aestronglyMeasurable h
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le cont
    (fun s hs => (hd s hs).1) ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr
      ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr hi))
  rw [intervalIntegral.integral_of_le ht.le,integral_Ioc_eq_integral_Ioo] at hf
  rw [← hf,← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le bound h

end CNSAV.Spatial
