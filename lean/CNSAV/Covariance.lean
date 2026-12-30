import CNSAV.Convection

/-! Normalize Lebesgue measure on each actual step. Both estimates for
the mean convection use the same centered integral in the residual. -/

namespace CNSAV.Paper
open Set MeasureTheory LocalLoad

variable {H V E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {u₀ : V} {u : ℝ → V}
    {K C : ℝ} {Z : Seminorm ℝ V} {t : ℕ → ℝ} {n cut : ℕ}

/-- Mean of the actual convective load on an interval with left index n. -/
noncomputable def meanLoad (B : V →L[ℝ] V →L[ℝ] V) (t : ℕ → ℝ) (u : ℝ → V) :=
  meanAt t (fun x => B (u x) (u x))

/-- The centered bilinear identity with the exact interval normalization.
Neither cross term requires differentiating a projection. -/
theorem mean_covariance (B : V →L[ℝ] V →L[ℝ] V) (hu : Continuous u) (hi : t n < t (n+1)) :
    let M := meanAt t u n
    meanLoad B t u n-B M M = meanAt t (fun x => B (u x-M) (u x-M)) n := by
  let a := ENNReal.ofReal (t (n+1)-t n)
  let μ := a⁻¹ • volume.restrict (Ioc (t n) (t (n+1)))
  have ha : a ≠ 0 := (ENNReal.ofReal_pos.mpr (sub_pos.mpr hi)).ne'
  haveI : IsProbabilityMeasure μ := by
    constructor
    rw [show μ = a⁻¹ • volume.restrict (Ioc (t n) (t (n+1))) from rfl,
      Measure.smul_apply,Measure.restrict_apply_univ,Real.volume_Ioc]
    exact ENNReal.inv_mul_cancel ha ENNReal.ofReal_ne_top
  have int (v : ℝ → V) (hv : Continuous v) : Integrable v μ :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hi.le).mp
      (hv.intervalIntegrable _ _ (μ := volume))).smul_measure (ENNReal.inv_ne_top.mpr ha)
  have eq (v : ℝ → V) : (∫ x, v x ∂μ) = meanAt t v n := by
    unfold μ a meanAt
    rw [integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal (sub_nonneg.mpr hi.le),
        intervalIntegral.integral_of_le hi.le]
  have hr := hu.sub (continuous_const (y := ∫ x, u x ∂μ))
  have e := covariance μ B u (int u hu) (int _ ((B.continuous.comp hr).clm_apply hr))
  dsimp only at e ⊢
  simp only [eq] at e
  exact sub_eq_of_eq_add' e

/-- A uniform pointwise estimate on a scaled linear image passes to the
mean with exactly the same constant. -/
theorem scaled_mean_map {v : ℝ → V} (D : V →L[ℝ] E) (hv : Continuous v)
    (hi : t n < t (n+1)) {L : ℝ} (hl : 0 ≤ L)
    (bound : ∀ s ∈ Icc (t n) (t (n+1)), L*‖D (v s)‖ ≤ C) :
    L*‖D (meanAt t v n)‖ ≤ C := by
  have h := meanAt_norm (u := fun s => (L • D) (v s)) hi (C := C) (fun s hs => by
    dsimp only
    rw [ContinuousLinearMap.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg hl]
    exact bound s hs)
  rw [meanAt,meanAt_map _ hv hi,inv_smul_smul₀ (sub_pos.mpr hi).ne',
    ContinuousLinearMap.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg hl] at h
  exact h

/-- Both time-scaled covariance estimates, from the fluctuation bounds
already proved on the Galerkin solution. -/
theorem Patch.covariance (d : Patch J u t cut n C) (p : VelocityEstimates J B Z K)
    (hu : Continuous u) (hi : t n < t (n+1)) (hb : 0 < t (n+1)) :
    let M := meanAt t u n
    let F := meanLoad B t u n-B M M
    Real.sqrt (t (n+1))*negativeNorm J F ≤ K*C^2*(relStep t n)^2 ∧
    t (n+1)*‖F‖ ≤ K*C^2*(relStep t n)^2 := by
  intro M F
  have h := hu.sub (continuous_const (y := M))
  have hv := (B.continuous.comp h).clm_apply h
  unfold F M
  rw [mean_covariance B hu hi]
  rw [show K*C^2*(relStep t n)^2=K*(C*relStep t n)^2 by ring]
  exact ⟨scaled_mean_map J.toContinuousLinearMap.adjoint hv hi (Real.sqrt_nonneg _)
      (fun _ hs => (p.square hb.le (d.fluct _ hs)).1),
    scaled_mean_map (ContinuousLinearMap.id ℝ V) hv hi hb.le
      (fun _ hs => (p.square hb.le (d.fluct _ hs)).2)⟩

/-- Adding the diffusion error to the same centered mean gives the full
local consistency term, in both norms of the paper. -/
theorem Patch.consistency (d : Patch J u t cut n C) (p : VelocityEstimates J B Z K)
    (hu : Continuous u) (hi : t n < t (n+1)) (hb : 0 < t (n+1)) :
    let M := meanAt t u n
    let Z' := stageValue cut t (u ∘ t) (n+1)
    let F := correctedMean J Z' M (meanLoad B t u n)-B M M
    Real.sqrt (t (n+1))*negativeNorm J F ≤ (K*C^2+C)*(relStep t n)^2 ∧
    t (n+1)*‖F‖ ≤ (K*C^2+C)*(relStep t n)^2 := by
  intro M Z' F
  let H := meanLoad B t u n-B M M
  have eq : F=H-stokesOperator J (Z'-M) := by unfold F H correctedMean; abel
  obtain ⟨h₁,h₂⟩ := d.covariance p hu hi hb
  rw [eq,add_mul]
  constructor
  · have hl := (negative_sub J H (stokesOperator J (Z'-M))).trans
      (add_le_add le_rfl (negative_stiffness J _))
    apply (mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg _)).trans
    rw [mul_add]
    exact add_le_add h₁ d.stage.grad
  · apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hb.le).trans
    rw [mul_add]
    exact add_le_add h₂ d.stage.image

end CNSAV.Paper
