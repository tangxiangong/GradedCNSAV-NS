import CNSAV.ErrorEquation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Startup error for the two backward Euler steps. The discrete negative
increment follows from the actual momentum equation. The corresponding
semidiscrete increment is estimated by integrating the negative norm of the
time derivative, including the integrable singularity at zero. -/

namespace CNSAV.Paper.Startup

open MeasureTheory Set
open scoped RealInnerProductSpace Interval

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- A negative-norm derivative bound of order `r⁻¹ᐟ²` gives an initial
increment of order `sqrt t`. The fundamental theorem is used at fixed
spatial dimension, with no uniform estimate at the initial point. -/
theorem reference_increment (J : H ≃L[ℝ] V) (u du : ℝ → V) {t C : ℝ} (ht : 0 ≤ t)
    (derivative : ∀ r ∈ uIcc 0 t, HasDerivAt u (du r) r)
    (integrable : IntervalIntegrable du volume 0 t)
    (bound : ∀ r ∈ Ioo 0 t, LocalLoad.negativeNorm J (du r) ≤ C/Real.sqrt r) :
    LocalLoad.negativeNorm J (u t-u 0) ≤ 2*C*Real.sqrt t := by
  let D := J.toContinuousLinearMap.adjoint
  have hfund := intervalIntegral.integral_eq_sub_of_hasDerivAt derivative integrable
  have hg : IntervalIntegrable (fun r => D (du r)) volume 0 t :=
    ⟨D.integrable_comp integrable.1, D.integrable_comp integrable.2⟩
  have hpow : IntervalIntegrable (fun r : ℝ => r^(-(1/2 : ℝ))) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hmaj : IntervalIntegrable (fun r : ℝ => C*r^(-(1/2 : ℝ))) volume 0 t :=
    hpow.const_mul _
  have hcompare : ∀ r ∈ Ioo 0 t, ‖D (du r)‖ ≤ C*r^(-(1/2 : ℝ)) := by
    intro r hr
    rw [Real.rpow_neg hr.1.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
    exact bound r hr
  have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
    (f := fun r => D (du r)) ht
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo ht hg.norm hmaj hcompare
  have hint : (∫ r : ℝ in 0..t, C*r^(-(1/2 : ℝ))) = 2*C*Real.sqrt t := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
    rw [show -(1/2 : ℝ)+1=1/2 by norm_num, Real.zero_rpow (by norm_num), sub_zero,
      ← Real.sqrt_eq_rpow]
    ring
  change ‖D (u t-u 0)‖ ≤ _
  rw [← hfund, ← D.intervalIntegral_comp_comm integrable]
  exact hnorm.trans (hmono.trans_eq hint)

open LocalLoad

/-- Startup bounds for the individual solutions. The only quantity
compared to the initial value is the reference solution. The first
convecting velocity is never differentiated. -/
structure Inputs (J : H ≃L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] V)
    (t : ℕ → ℝ) (u₀ : V) (U ref : ℕ → V) (M : ℝ) : Prop where
  /-- Mass bounds from the two energy laws. -/
  mass : ∀ n < 2, ‖U (n+1)‖+‖ref (n+1)‖ ≤ M
  /-- First-order spatial bounds after multiplying by the square root of time. -/
  grad : ∀ n < 2, Real.sqrt (t (n+1))*(‖J.symm (U (n+1))‖+‖J.symm (ref (n+1))‖) ≤ M
  /-- Consequence of the derivative integral in reference_increment. -/
  refBound : ∀ n < 2, negativeNorm J (ref (n+1)-u₀) ≤ M*Real.sqrt (t (n+1))
  /-- Dual estimates for the two transported velocities in the effective equation. -/
  convection : ∀ n < 2, ∀ a, stokesShift J 1 (t (n+1)-t n) a=U n →
    Real.sqrt (t (n+1))*(negativeNorm J (B (U n) (U (n+1)))+negativeNorm J (B (U n) a)) ≤ M

variable {N cut : ℕ} {t : ℕ → ℝ} {τ α γ M : ℝ} {u₀ : V}
    {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {U P ref : ℕ → V} {S : ℕ → ℝ}

/-- Uniform factor for the startup increments, using τ ≤ T. -/
noncomputable def incrementFactor (g : Grid N t τ α) (γ : ℝ) (u₀ : V) (M : ℝ) :=
  (2+scalarConstant g γ u₀*(t (N+2))^2)*M

/-- Each numerical increment follows from the effective Oseen equation. -/
theorem numerical_increment [FiniteDimensional ℝ V] (g : Grid N t τ α)
    (sol : WeightedTrajectory (N+2) cut t 1 γ u₀ J B U P S) (hγ : 0 ≤ γ)
    (hT : γ*t (N+2) ≤ 1) (bounds : Inputs J B t u₀ U ref M)
    {n : ℕ} (hn : n < 2) :
    negativeNorm J (U (n+1)-U n) ≤ incrementFactor g γ u₀ M*Real.sqrt (t (n+1)) := by
  have hc := hn.trans_le sol.starts
  have hn' := hc.trans_le sol.last
  let k := t (n+1)-t n
  let χ := SAV.deviation γ t S n
  let a₀ := Real.sqrt (t (n+1))
  let D := scalarConstant g γ u₀*(t (N+2))^2
  have hD : 0 ≤ D := mul_nonneg (scalarConstant_nonneg g γ u₀) (sq_nonneg _)
  have hs := sol.time_nonneg hn'.le
  have ht := hs.trans_lt (sol.inc n hn')
  have hk : 0 ≤ k := sub_nonneg.mpr (sol.inc n hn').le
  have hkt : k ≤ t (n+1) := sub_le_self _ hs
  have ha₀ : 0 < a₀ := Real.sqrt_pos_of_pos ht
  have hg := bounds.grad n hn
  have hχ : |χ| ≤ D := by
    have h := scalar_early g sol hγ hT hc
    have hm' := nodes_mono sol.inc hn' le_rfl
    exact ((le_add_of_nonneg_left (abs_nonneg _)).trans h).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk (hkt.trans hm') 2) (scalarConstant_nonneg g γ u₀))
  obtain ⟨a,ha,hload⟩ := predicted_load sol hc
  have hθ : velocityWeight cut t n=1 := by simp [velocityWeight,hc,weightedTheta,hn]
  rw [hθ,one_mul] at ha
  rw [euler_stage t U hn sol.starts,history,if_pos hn] at hload
  have hcon := bounds.convection n hn a ha
  let F := stokesOperator J (U (n+1))+B (U n) (U (n+1))+χ • B (U n) a
  have heq : U (n+1)-U n= -k • F := by
    have eq := (sol.advance n hn').momentum
    rw [hθ,stage,one_smul,sub_self,zero_smul,add_zero,mul_one,
      mul_assoc (t (n+1)-t n),mul_smul] at eq
    have h' := hload
    simp only [SAV.deviation,add_sub_cancel] at h'
    rw [h'] at eq
    have h := eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact eq :
      U (n+1)-U n+((t (n+1)-t n) • stokesOperator J (U (n+1))+
        (t (n+1)-t n) • (B (U n) (U (n+1))+χ • B (U n) a))=0)
    rw [h]
    unfold k F
    module
  have hf : a₀*negativeNorm J F ≤ (2+D)*M := by
    let A := stokesOperator J (U (n+1))
    let C := B (U n) (U (n+1))
    let E := B (U n) a
    have h₁ := negative_add J (A+C) (χ • E)
    rw [negative_smul] at h₁
    have h₂ := negative_add J A C
    have h₃ := negative_stiffness J (U (n+1))
    have he' : a₀*negativeNorm J E ≤ M := by
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) ha₀.le).trans hcon
    have h₄ := mul_le_mul hχ he' (mul_nonneg ha₀.le (norm_nonneg _)) hD
    have h₅ := mul_nonneg ha₀.le (norm_nonneg (J.symm (ref (n+1))))
    have h₆ := mul_nonneg ha₀.le (show 0 ≤ negativeNorm J E from norm_nonneg _)
    change a₀*negativeNorm J (A+C+χ • E) ≤ _
    change a₀*(negativeNorm J C+negativeNorm J E) ≤ M at hcon
    change a₀*_ ≤ M at hg
    change negativeNorm J A ≤ _ at h₃
    linarith only [h₄,h₅,h₆,hcon,hg,mul_le_mul_of_nonneg_left h₁ ha₀.le,
      mul_le_mul_of_nonneg_left h₂ ha₀.le,mul_le_mul_of_nonneg_left h₃ ha₀.le]
  rw [heq,negative_smul,abs_neg,abs_of_nonneg hk]
  have he := mul_le_mul_of_nonneg_right hf ha₀.le
  have hpow : a₀^2=t (n+1) := Real.sq_sqrt ht.le
  change k*negativeNorm J F ≤ (2+D)*M*a₀
  have hkt' := hkt.trans_eq hpow.symm
  exact (mul_le_mul_of_nonneg_right hkt' (show 0 ≤ negativeNorm J F from norm_nonneg _)).trans (by
    change _ ≤ (2+D)*M*a₀
    convert he using 1
    ring)

/-- Startup constant for the negative norm, mass, and accumulated gradient. -/
noncomputable def startupFactor (g : Grid N t τ α) (γ : ℝ) (u₀ : V) (M : ℝ) :=
  negativeWeight g*(2*incrementFactor g γ u₀ M+M)^2+2*M^2

/-- The two backward Euler steps cost at most a constant times the
corresponding positive time. No initial gradient enters this bound. -/
theorem estimate [FiniteDimensional ℝ V] (g : Grid N t τ α)
    (sol : WeightedTrajectory (N+2) cut t 1 γ u₀ J B U P S)
    (hγ : 0 ≤ γ) (hT : γ*t (N+2) ≤ 1) (hM : 0 ≤ M)
    (bounds : Inputs J B t u₀ U ref M) {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ 2) :
    combined J g cut (err U ref) i ≤ startupFactor g γ u₀ M*t i := by
  let e := err U ref
  let D := incrementFactor g γ u₀ M
  have hd : 0 ≤ D := by
    have hh := scalarConstant_nonneg g γ u₀
    unfold D incrementFactor
    positivity
  have hn : 0 ≤ negativeWeight g := zero_le_one.trans (negativeWeight_one g)
  have hti := sol.time_nonneg (show i ≤ N+2 by omega)
  have inc (n : ℕ) (hn : n < 2) := numerical_increment g sol hγ hT bounds hn
  have hu : negativeNorm J (U i-u₀) ≤ 2*D*Real.sqrt (t i) := by
    interval_cases i
    · have hh := inc 0 (by decide)
      rw [sol.initial] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right (by change D ≤ 2*D; linarith) (Real.sqrt_nonneg _))
    · have hh := inc 0 (by decide)
      rw [sol.initial] at hh
      have ht : t 1 ≤ t 2 := (sol.inc 1 (by omega)).le
      have h₁ := hh.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht) hd)
      have h₂ := inc 1 (by decide)
      rw [show U 2-u₀=(U 2-U 1)+(U 1-u₀) by abel]
      exact (negative_add J _ _).trans ((add_le_add h₂ h₁).trans_eq (by unfold D; ring))
  have hstep (j : ℕ) (hj : j < 2) :
      ‖e (j+1)‖^2 ≤ M^2 ∧ expenditure cut J t e (j+1) ≤ k t (j+1)*M^2/2 := by
    have ht := sol.time_nonneg (show j+1 ≤ N+2 by omega)
    have hk : 0 ≤ k t (j+1) := sub_nonneg.mpr (sol.inc j (by omega)).le
    have h₁ := pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (bounds.mass j hj)) 2
    have hg : Real.sqrt (t (j+1))*‖J.symm (e (j+1))‖ ≤ M := by
      unfold e err
      rw [map_sub]
      exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.sqrt_nonneg _)).trans (bounds.grad j hj)
    have h₂ := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hg 2
    rw [mul_pow,Real.sq_sqrt ht] at h₂
    change ‖e (j+1)‖^2 ≤ _ at h₁
    refine ⟨h₁,?_⟩
    rw [expenditure,gradientBudget,euler_stage t e hj sol.starts]
    linarith only [mul_le_mul_of_nonneg_left h₁ hk,mul_le_mul_of_nonneg_left h₂ hk]
  have hp : ‖e i‖^2 ≤ M^2 := by
    simpa only [Nat.sub_add_cancel hi] using (hstep (i-1) (by omega)).1
  have hsum : ∑ j ∈ Finset.range i, expenditure cut J t e (j+1) ≤ t i*M^2/2 := by
    have h := Finset.sum_le_sum (s := Finset.range i)
      (fun j hj => (hstep j ((Finset.mem_range.mp hj).trans_le hi')).2)
    simp only [k,Nat.add_sub_cancel,← Finset.sum_div,← Finset.sum_mul,
      Finset.sum_range_sub,sol.origin,sub_zero] at h
    exact h
  have hneg : negativeNorm J (e i) ≤ (2*D+M)*Real.sqrt (t i) := by
    have hr := bounds.refBound (i-1) (by omega)
    rw [Nat.sub_add_cancel hi] at hr
    rw [show e i=(U i-u₀)-(ref i-u₀) by unfold e err; abel]
    exact (negative_sub J _ _).trans ((add_le_add hu hr).trans_eq (by ring))
  have hsq := pow_le_pow_left₀ (show 0 ≤ negativeNorm J (e i) from norm_nonneg _) hneg 2
  rw [mul_pow,Real.sq_sqrt hti] at hsq
  change combined J g cut e i ≤ (negativeWeight g*(2*D+M)^2+2*M^2)*t i
  rw [combined,energy,TimeWeightedEnergy.energy,TimeWeightedEnergy.negSq,
    LocalAbsorption.inverse_identity J (stokes J) (stokes_apply J),← negativeNorm_sq]
  linarith only [mul_le_mul_of_nonneg_left hsq hn,mul_le_mul_of_nonneg_left hp hti,
    hsum,mul_nonneg hti (sq_nonneg M)]

end CNSAV.Paper.Startup
