import CNSAV.PaperData

/-! The integrated reference equation is the only time evolution imposed
on the reference samples. The right-hand sides below are computed from
the numerical history, the mean velocity and the mean convection. -/
namespace CNSAV.Paper
open scoped RealInnerProductSpace
open LocalLoad

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The semidiscrete equation integrated on the interval with left index n.
M and F denote the two integral means on that interval. -/
def Integrated (J : H ≃L[ℝ] V) (t : ℕ → ℝ) (ref M F : ℕ → V) (n : ℕ) : Prop :=
  ref (n+1)-ref n+(t (n+1)-t n) • (stokesOperator J (M n)+F n)=0

/-- Reference convection with the stiffness consistency error included. -/
noncomputable def correctedMean (J : H ≃L[ℝ] V) (Z M F : V) :=
  F-stokesOperator J (Z-M)

/-- Subtract the integrated reference equation in the mass space. The
computed coefficient has its full dependence on the two scalar values. -/
theorem momentum_error (J : H ≃L[ℝ] V) {t : ℕ → ℝ} {ref M F : ℕ → V}
    {cut n : ℕ} {γ : ℝ} {G : V} {U : ℕ → V} {S : ℕ → ℝ}
    (num : Step (velocityWeight cut t n) (savWeight n) (t (n+1)-t n)
      1 γ (beta γ t n) (stokesOperator J).toLinearMap G (U (n+1)) (U n) (S (n+1)) (S n))
    (sem : Integrated J t ref M F n) :
    let k := t (n+1)-t n
    let e := err U ref
    let W := stageValue cut t e (n+1)
    let Z := stageValue cut t ref (n+1)
    e (n+1)-e n+k • stokesOperator J W =
      k • (correctedMean J Z (M n) (F n)-(1+SAV.deviation γ t S n) • G) := by
  have h := num.momentum
  rw [mul_one] at h
  have hu : U (n+1)-U n= -((t (n+1)-t n) • stokesOperator J (stageValue cut t U (n+1))) -
      ((t (n+1)-t n)*beta γ t n*scalarStage (savWeight n) (S (n+1)) (S n)) • G := by
    simp only [stageValue,Nat.add_sub_cancel]
    simpa only [sub_eq_add_neg,add_comm] using eq_sub_of_add_eq (eq_neg_of_add_eq_zero_left h)
  unfold Integrated at sem
  have hr := eq_neg_of_add_eq_zero_left sem
  dsimp only
  rw [stage_sub,show err U ref (n+1)-err U ref n=(U (n+1)-U n)-(ref (n+1)-ref n)
    by unfold err; abel,hu,hr,correctedMean,map_sub,map_sub,SAV.deviation]
  module

/-- Convert the convective load to the semi-implicit expression used
by the initial-interval analysis. The computed scalar never divides a vector. -/
theorem predicted_load [FiniteDimensional ℝ V] {N cut : ℕ} {t : ℕ → ℝ} {γ : ℝ} {u₀ : V}
    {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {U P : ℕ → V} {S : ℕ → ℝ}
    (sol : WeightedTrajectory N cut t 1 γ u₀ J B U P S) {n : ℕ} (hn : n < cut) :
    let c := velocityWeight cut t n*(t (n+1)-t n)
    let Y := history t U n
    let Q := stageValue cut t U (n+1)
    ∃ a : V, stokesShift J 1 c a=U n ∧
      (1+SAV.deviation γ t S n) • convectionLoad B t U P n =
        B Y Q+SAV.deviation γ t S n • B Y a := by
  obtain ⟨w,hw,_,_,_,he⟩ := sol.initial_work zero_le_one hn
  let c := velocityWeight cut t n*(t (n+1)-t n)
  refine ⟨P n+c • w,?_,?_⟩
  · rw [map_add,map_smul,hw]
    exact sol.oseen n hn
  · simp only [SAV.deviation,stageValue,Nat.add_sub_cancel,add_sub_cancel]
    exact he

omit [CompleteSpace V] in
/-- Algebraic decomposition that separates the fluctuation, weighted
average, extrapolation, and SAV contributions. -/
theorem initial_split (B : V →L[ℝ] V →L[ℝ] V) (Q W Z M Y a C : V)
    (χ : ℝ) (hw : W=Q-Z) :
    C-(B Y Q+χ • B Y a)=
      (C-B M M)-B Y W-B Y (Z-M)-B (Y-M) M-χ • B Y a := by
  rw [hw]
  simp only [map_sub,ContinuousLinearMap.sub_apply]
  abel

/-- Uniform dual estimate after splitting the convection. The first
three bounds involve only consistency or the known extrapolation. -/
theorem initial_dual_bound (J : H ≃L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] V)
    (W Z M Y a C : V) {χ ξ l K L A R t : ℝ}
    (hχ : |χ| ≤ A*l) (hl : 0 ≤ l) (hA : 0 ≤ A)
    (hM : Real.sqrt t*negativeNorm J (C-B M M) ≤ L*l)
    (hZ : Real.sqrt t*negativeNorm J (B Y (Z-M)) ≤ L*l)
    (ha : Real.sqrt t*negativeNorm J (B Y a) ≤ R)
    (hw : negativeNorm J (B Y W) ≤ K*‖W‖)
    (hy : Real.sqrt t*negativeNorm J (B (Y-M) M) ≤ K*Real.sqrt t*ξ+L*l) :
    Real.sqrt t*negativeNorm J ((C-B M M)-B Y W-B Y (Z-M)-B (Y-M) M-χ • B Y a) ≤
      K*Real.sqrt t*(‖W‖+ξ)+(3*L+A*R)*l := by
  have sub (v w : V) := mul_le_mul_of_nonneg_left (negative_sub J v w) (Real.sqrt_nonneg t)
  let E := C-B M M
  let u := E-B Y W
  let v := u-B Y (Z-M)
  let w := v-B (Y-M) M
  have he := sub w (χ • B Y a)
  rw [negative_smul] at he
  have h₁ := mul_le_mul_of_nonneg_left hw (Real.sqrt_nonneg t)
  have h₂ := mul_le_mul hχ ha (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (mul_nonneg hA hl)
  have h₃ := sub E (B Y W)
  have h₄ := sub u (B Y (Z-M))
  have h₅ := sub v (B (Y-M) M)
  dsimp only [w,v,u,E] at he h₃ h₄ h₅
  linarith only [hM,hZ,hy,h₁,h₂,he,h₃,h₄,h₅]

end CNSAV.Paper
