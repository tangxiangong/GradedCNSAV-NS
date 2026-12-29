import CNSAV.PaperTheorem
import CNSAV.WeightedIdentity
import CNSAV.GradientBudget

/-! A direct test by the discrete Stokes image of the stage. Clipping
time at the last predicted node gives the same polarization on the
ordinary CN tail, with no loss of a power of the maximum step. -/
namespace CNSAV.Paper
open scoped RealInnerProductSpace BigOperators

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Squared gradient error with the exact node weight. -/
noncomputable def gradEnergy (cut : ℕ) (J : H ≃L[ℝ] V) (t : ℕ → ℝ) (e : ℕ → V) (i : ℕ) :=
  (clipped cut t i)^2*‖J.symm (e i)‖^2

variable [CompleteSpace H] [CompleteSpace V]

/-- The two parts of the time mesh are tested by the same weighted
Stokes vector. This includes the positive stage diffusion term. -/
theorem gradient_test (J : H ≃L[ℝ] V) (u v W f : V) {a b s t : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ t) (hst : s < t) (hstep : b-a ≤ t-s)
    (hw : (b+a) • W=b • u+a • v)
    (equation : u-v+(t-s) • stokesOperator J W=(t-s) • f) :
    b^2*‖J.symm u‖^2-a^2*‖J.symm v‖^2+(t-s)*b*a*‖stokesOperator J W‖^2 ≤
      2*(t-s)*t*‖J.symm W‖^2+(t-s)*t^2*‖f‖^2 := by
  have hw' := congrArg (fun x => J.symm x) hw
  simp only [map_smul,map_add] at hw'
  have hpol := Weights.gradient_identity ha hab (J.symm u) (J.symm v) (J.symm W) hw'
  have ht := ha.trans_le (hab.trans hb)
  have hb' := ha.trans_le hab
  have hk := sub_nonneg.mpr hst.le
  have he := congrArg (fun x : V => ⟪x,stokesOperator J W⟫) equation
  simp only [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    ← stokesOperator_symmetric J (u-v) W] at he
  rw [test_stokesOperator J (u-v) W,map_sub] at he
  have hsq : 2*⟪f,stokesOperator J W⟫ ≤ ‖f‖^2+‖stokesOperator J W‖^2 := by
    have h := sq_nonneg ‖f-stokesOperator J W‖
    rw [norm_sub_sq_real] at h
    linarith
  have hcoef : b^2-a^2 ≤ 2*(t-s)*t := by
    have h := mul_le_mul hstep (by linarith : b+a ≤ 2*t) (add_pos hb' ha).le hk
    linarith only [h]
  have hba : b*a ≤ t^2 := (mul_le_mul hb (hab.trans hb) ha.le ht.le).trans_eq (pow_two _).symm
  have h₁ := mul_le_mul_of_nonneg_left hsq (show 0 ≤ (t-s)*b*a by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖J.symm W‖)
  have h₃ := mul_le_mul_of_nonneg_right hba (mul_nonneg hk (sq_nonneg ‖f‖))
  have h₄ := congrArg (fun x => 2*b*a*x) he
  linarith only [hpol,h₁,h₂,h₃,h₄]

/-- Actual velocity residual, before estimating its mass norm. -/
noncomputable def massResidual (J : H ≃L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] V)
    (cut : ℕ) (γ : ℝ) (t S : ℕ → ℝ) (U P ref M F : ℕ → V) (n : ℕ) :=
  correctedMean J (stageValue cut t ref (n+1)) (M n) (F n)-
    (1+SAV.deviation γ t S n) • convectionLoad B t U P n

/-- Squared stiffness consistency error, with its two time weights. -/
noncomputable def diffusionCost (J : H ≃L[ℝ] V) (cut : ℕ)
    (t : ℕ → ℝ) (ref M : ℕ → V) (n : ℕ) :=
  (t (n+1))^2*‖stokesOperator J (stageValue cut t ref (n+1)-M n)‖^2

/-- The gradient test specialized to the actual numerical trajectory. -/
theorem gradient_test_step {N cut : ℕ} {t : ℕ → ℝ} {γ : ℝ} {u₀ : V}
    {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {U P : ℕ → V} {S : ℕ → ℝ}
    {ref M F : ℕ → V} (sol : WeightedTrajectory N cut t 1 γ u₀ J B U P S)
    {n : ℕ} (lo : 2 ≤ n) (hi : n < N) (sem : Integrated J t ref M F n) :
    let e := err U ref
    let f := massResidual J B cut γ t S U P ref M F n
    gradEnergy cut J t e (n+1)-gradEnergy cut J t e n ≤
      2*gradientBudget cut J t e (n+1)+k t (n+1)*(t (n+1))^2*‖f‖^2 := by
  have ht := sol.inc n hi
  have h₀ := sol.inc 0 (by omega)
  rw [sol.origin] at h₀
  have hc := sol.starts
  have hs := h₀.trans_le (nodes_mono sol.inc (by omega : 1 ≤ n) hi.le)
  have ha : 0 < clipped cut t n := h₀.trans_le
    (nodes_mono sol.inc (by omega : 1 ≤ min n cut) (by omega))
  have hb : clipped cut t (n+1) ≤ t (n+1) := nodes_mono sol.inc (min_le_left _ _) hi
  have hab : clipped cut t n ≤ clipped cut t (n+1) := nodes_mono sol.inc
    (min_le_min (Nat.le_succ n) le_rfl) ((min_le_left _ _).trans hi)
  have hk : clipped cut t (n+1)-clipped cut t n ≤ t (n+1)-t n := by
    by_cases h : n < cut
    · simp only [clipped,min_eq_left (show n+1 ≤ cut by omega),min_eq_left h.le,le_refl]
    · simp only [clipped,min_eq_right (show cut ≤ n+1 by omega),min_eq_right (le_of_not_gt h)]
      linarith
  have h := gradient_test J _ _ _ _ ha hab hb ht hk (clipped_stage t (err U ref) lo hs ht)
    (momentum_error J (sol.advance n hi) sem)
  have hh := ha.trans_le hab
  have hstep := sub_nonneg.mpr ht.le
  apply (le_add_of_nonneg_right (by positivity)).trans h |>.trans
  simp only [gradientBudget,k,Nat.add_sub_cancel,massResidual]
  exact le_of_eq (by ring)

end CNSAV.Paper
