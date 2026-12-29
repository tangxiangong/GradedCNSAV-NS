import CNSAV.LocalRates
import CNSAV.MidpointConsistency
import Mathlib.Algebra.BigOperators.Intervals

/-! Summation by parts converts the forward weighted estimate into a
second-order estimate of the stage gradient on every positive-time interval. -/

namespace CNSAV.Paper
open scoped RealInnerProductSpace BigOperators

private theorem abel_increment {x y r A D : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hr : 0 < r) (hr₁ : r ≤ 1) (hD : 0 ≤ D) (hA : A ≤ D*x^(1-r)) :
    A/x-A/y ≤ D/r*(x^(-r)-y^(-r)) := by
  have hy := hx.trans_le hxy
  have hp := graded_power_increment (inv_nonneg.mpr hy.le) (inv_pos.mpr hx) hr hr₁
  rw [Real.inv_rpow hx.le,Real.inv_rpow hx.le,Real.inv_rpow hy.le,
      ← Real.rpow_neg hx.le,← Real.rpow_neg hx.le,← Real.rpow_neg hy.le,
      show -(r-1) = 1-r by ring] at hp
  calc
    _ = A*(x⁻¹-y⁻¹) := by simp only [div_eq_mul_inv]; ring
    _ ≤ D*x^(1-r)*(x⁻¹-y⁻¹) := mul_le_mul_of_nonneg_right hA
      (sub_nonneg.mpr (by simpa only [one_div] using one_div_le_one_div_of_le hx hxy))
    _ = D*((x⁻¹-y⁻¹)*x^(1-r)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hp hD).trans_eq (by ring)

/-- A bound on the weighted sums through every time level implies an
unweighted bound for any interval ending at N. This uses no step ratios. -/
theorem stage_abel_bound (t a : ℕ → ℝ) {m N : ℕ} {r D : ℝ}
    (hm : 1 ≤ m) (hN : m ≤ N) (hr : 0 < r) (hr₁ : r ≤ 1) (hD : 0 ≤ D)
    (pos : ∀ i, 1 ≤ i → i ≤ N → 0 < t i)
    (inc : ∀ i < N, t i ≤ t (i+1))
    (nonneg : ∀ i, 1 ≤ i → i ≤ N → 0 ≤ a i)
    (weights : ∀ i, 1 ≤ i → i ≤ N →
      ∑ j ∈ Finset.range i, a (j+1) ≤ D*(t i)^(1-r)) :
    ∑ i ∈ Finset.Icc m N, a i / t i ≤ D/r*(t m)^(-r) := by
  let F (i : ℕ) := ∑ j ∈ Finset.range i, a (j+1)
  have recF (i : ℕ) : F (i+1) = F i+a (i+1) := Finset.sum_range_succ _ i
  have aux (n : ℕ) (hmn : m ≤ n) (hn : n ≤ N) :
      ∑ i ∈ Finset.Icc m n, a i/t i ≤
        F n/t n + D/r*((t m)^(-r)-(t n)^(-r)) := by
    induction n, hmn using Nat.le_induction with
    | base =>
      rw [Finset.Icc_self, Finset.sum_singleton, sub_self,mul_zero,add_zero]
      have h : 0 ≤ F (m-1) := Finset.sum_nonneg fun i hi =>
        nonneg _ (by omega) (by have := Finset.mem_range.mp hi; omega)
      have hstep : F m = F (m-1)+a m := by
        simpa only [Nat.sub_add_cancel hm] using recF (m-1)
      exact div_le_div_of_nonneg_right
        ((le_add_of_nonneg_left h).trans_eq hstep.symm) (pos m hm hn).le
    | succ i hi ih =>
      have h1 := ih (by omega)
      have h2 := abel_increment (pos i (by omega) (by omega)) (inc i (by omega)) hr hr₁ hD
        (weights i (by omega) (by omega))
      change F i/t i-F i/t (i+1) ≤ _ at h2
      rw [Finset.sum_Icc_succ_top (by omega), recF,add_div]
      linarith only [h1,h2]
  have hT := pos N (hm.trans hN) le_rfl
  have hfinal : F N/t N ≤ D/r*(t N)^(-r) := by
    calc
      _ ≤ D*(t N)^(1-r)/t N :=
        div_le_div_of_nonneg_right (weights N (hm.trans hN) le_rfl) hT.le
      _ = D*(t N)^(-r) := by
        rw [mul_div_assoc, ← Real.rpow_sub_one hT.ne', show 1-r-1 = -r by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_div_self hD hr hr₁) (by positivity)
  linarith only [aux N hN le_rfl,hfinal]

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Weighted squared error of the stage of a sequence against midpoint samples. -/
noncomputable def stageDeviation (cut : ℕ) (J : H ≃L[ℝ] V) (t : ℕ → ℝ) (U mid : ℕ → V) (i : ℕ) : ℝ :=
  k t i * t i * ‖J.symm (stageValue cut t U i-mid i)‖^2

omit [CompleteSpace H] [CompleteSpace V] in
private theorem stage_split (cut : ℕ) (J : H ≃L[ℝ] V) (t : ℕ → ℝ) (U ref mid : ℕ → V)
    (i : ℕ) (hk : 0 ≤ k t i) (ht : 0 ≤ t i) :
    stageDeviation cut J t U mid i ≤
      8*expenditure cut J t (fun n => U n-ref n) i + 2*stageDeviation cut J t ref mid i := by
  let e := fun n => U n-ref n
  let a := J.symm (stageValue cut t e i)
  let b := J.symm (stageValue cut t ref i - mid i)
  have hs : stageValue cut t e i = stageValue cut t U i-stageValue cut t ref i := by
    simp only [stageValue,CNSAV.stage,e,smul_sub]
    abel
  have hs' : J.symm (stageValue cut t U i-mid i) = a+b := by
    unfold a b
    rw [hs,← map_add,sub_add_sub_cancel]
  have hh : ‖a+b‖^2 ≤ 2*‖a‖^2+2*‖b‖^2 := by
    have hp := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
    nlinarith only [hp,sq_nonneg (‖a‖-‖b‖)]
  have hp := mul_le_mul_of_nonneg_left hh (mul_nonneg hk ht)
  unfold stageDeviation expenditure gradientBudget
  rw [hs']
  change k t i*t i*‖a+b‖^2 ≤
    8*((k t i*‖e i‖^2+k t i*t i*‖a‖^2)/4) + 2*(k t i*t i*‖b‖^2)
  linarith only [hp,mul_nonneg hk (sq_nonneg ‖e i‖)]

/-- Second-order gradient error for the computed weighted stages compared
with the semidiscrete solution at the midpoints. The extra inputs concern
only the reference solution, including its Taylor error on regular steps. -/
theorem midpoint_gradient_convergence [FiniteDimensional ℝ V]
    {N cut j : ℕ} {t : ℕ → ℝ} {τ α γ : ℝ} {u₀ : V}
    {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {U P ref M F : ℕ → V}
    {S : ℕ → ℝ} {g : Grid N t τ α} {c : Controls}
    (sol : WeightedTrajectory (N+2) cut t 1 γ u₀ J B U P S)
    (data : AnalyticInputs J B g c cut j u₀ U ref M F P S γ)
    (hγ : 0 < γ) (hT : γ*t (N+2) ≤ 1) (small : 6*c.b*τ ≤ 1/2)
    (hτ : τ ≤ restartThreshold g c γ u₀)
    (mid : ℕ → V) {R : ℝ} (hR : 0 ≤ R)
    (start : stageDeviation cut J t ref mid 1 + stageDeviation cut J t ref mid 2 ≤ R*t 1)
    (regular : ∀ j < N, stageDeviation cut J t ref mid (j+3) ≤
      R*k t (j+3)*(residualSize t j)^2) :
    let D := 8*timeConstant g c γ u₀+2*(R*g.startGrade^4+R*g.grade^4/(4*α-3))
    ∀ m, 1 ≤ m → m ≤ N+2 →
      Real.sqrt (∑ i ∈ Finset.Icc m (N+2),
        k t i * ‖J.symm (stageValue cut t U i - mid i)‖^2) ≤
        Real.sqrt (D/(4-4*α))*g.grade^2*k t m^2*(t m)^(-(2:ℝ)) := by
  intro D m hm hN
  let e := err U ref
  have hα := g.alphaUpper

  have ht i (hi : 1 ≤ i) (hin : i ≤ N+2) : 0 < t i := by
    cases i with
    | zero => omega
    | succ i => exact (sol.time_nonneg (by omega)).trans_lt (sol.inc i (by omega))
  have hk i (hi : 1 ≤ i) (hin : i ≤ N+2) : 0 ≤ k t i := by
    cases i with
    | zero => omega
    | succ i => exact (sub_nonneg.mpr (sol.inc i (by omega)).le)
  have pos (v : ℕ → V) i (hi : 1 ≤ i) (hin : i ≤ N+2) :
      0 ≤ stageDeviation cut J t v mid i :=
    mul_nonneg (mul_nonneg (hk i hi hin) (sol.time_nonneg hin)) (sq_nonneg _)
  have hα₀ := g.alphaLower
  have hD : 0 ≤ D := by
    have hC := timeConstant_nonneg sol g c
    have hp : 0 < 4*α-3 := by linarith
    unfold D
    positivity
  have weights (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ N+2) :
      ∑ i ∈ Finset.range n, stageDeviation cut J t U mid (i+1) ≤
        D*τ^4*(t n)^(1-(4-4*α)) := by
    have hr := midpoint_consistency_sum g _ hR sol.origin sol.inc (pos ref) start regular n hn hn'
    have he := nonlinear_convergence sol data hγ hT small hτ hn hn'
    unfold combined at he
    have he₀ := (energy_control g cut J e (sol.time_nonneg hn')).1
    have hs : (∑ i ∈ Finset.range n, stageDeviation cut J t U mid (i+1)) ≤
        ∑ i ∈ Finset.range n, (8*expenditure cut J t e (i+1) + 2*stageDeviation cut J t ref mid (i+1)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      exact stage_split cut J t U ref mid _ (hk _ (by omega) (by omega)) (sol.time_nonneg (by omega))
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at hs
    rw [show 1-(4-4*α) = 4*α-3 by ring]
    unfold D
    dsimp only [e] at he₀ hs
    linarith only [hr,he,he₀,hs]
  have hT := ht m hm hN
  have hr : 0 < 4-4*α := by linarith
  have hab := stage_abel_bound t _ hm hN hr (by linarith) (mul_nonneg hD (by positivity : 0 ≤ τ^4))
    ht (fun i hi => (sol.inc i hi).le) (pos U) weights
  have eq : (∑ i ∈ Finset.Icc m (N+2), k t i * ‖J.symm (stageValue cut t U i - mid i)‖^2) =
      ∑ i ∈ Finset.Icc m (N+2), stageDeviation cut J t U mid i/t i := by
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨hi₁,hi₂⟩ := Finset.mem_Icc.mp hi
    have htpos := ht i (hm.trans hi₁) hi₂
    unfold stageDeviation
    field_simp [htpos.ne']
  rw [eq]
  apply (Real.sqrt_le_iff).2
  refine ⟨by positivity, hab.trans ?_⟩
  have hg : τ*(t m)^α ≤ g.grade*k t m := by
    cases m with
    | zero => omega
    | succ m => exact g.lower m (by omega)
  have bound := local_step_power hT g.tau_pos hg 4 4
  have hcoeff : 0 ≤ D/(4-4*α) := by positivity
  calc
    _ = D/(4-4*α)*(τ^4*(t m)^((4:ℕ)*α-4)) := by
      rw [show -(4-4*α) = (4:ℕ)*α-4 by norm_num]
      ring
    _ ≤ D/(4-4*α)*(g.grade^4*k t m^4*(t m)^(-(4:ℝ))) :=
      mul_le_mul_of_nonneg_left bound hcoeff
    _ = _ := by
      rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hcoeff,← Real.rpow_mul_natCast hT.le,
        show -(2:ℝ)*(2:ℕ) = -4 by norm_num]
      ring

private theorem adjacent_power {s t a b L M : ℝ}
    (hs : 0 < s) (ht : 0 < t) (ha : 0 ≤ a) (hM : 1 ≤ M)
    (time : t ≤ M*s) (step : a ≤ L^2*b) :
    a^2*s^(-(5/2:ℝ)) ≤ L^4*M^(5/2:ℝ)*(b^2*t^(-(5/2:ℝ))) := by
  have hM₀ : 0 < M := by linarith
  have pow := Real.rpow_le_rpow ht.le time (by norm_num : (0:ℝ) ≤ 5/2)
  rw [Real.mul_rpow hM₀.le hs.le] at pow
  rw [Real.rpow_neg hs.le,Real.rpow_neg ht.le]
  have h := mul_le_mul (pow_le_pow_left₀ ha step 2) pow
    (Real.rpow_nonneg ht.le _) (sq_nonneg _)
  have ht' := Real.rpow_pos_of_pos ht (5/2)
  have hs' := Real.rpow_pos_of_pos hs (5/2)
  field_simp
  linarith only [h]

/-- The additional nodal gradient estimate gives a pointwise rate for
the two numerical stage weights. The only further input is the midpoint
consistency of the reference samples, including the two Euler starts. -/
theorem pointwise_midpoint_gradient [FiniteDimensional ℝ V]
    {N cut j : ℕ} {t : ℕ → ℝ} {τ α γ : ℝ} {u₀ : V}
    {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {U P ref M F : ℕ → V}
    {S : ℕ → ℝ} {g : Grid N t τ α} {c : Controls}
    (sol : WeightedTrajectory (N+2) cut t 1 γ u₀ J B U P S)
    (data : AnalyticInputs J B g c cut j u₀ U ref M F P S γ)
    (high : GradientInputs J B g cut U ref M F)
    (hγ : 0 < γ) (hT : γ*t (N+2) ≤ 1) (small : 6*c.b*τ ≤ 1/2)
    (hτ : τ ≤ restartThreshold g c γ u₀)
    (mid : ℕ → V) {R : ℝ} {m : ℕ} (hm : 1 ≤ m) (hN : m ≤ N+2)
    (reference : ‖J.symm (stageValue cut t ref m-mid m)‖ ≤ R*(k t m)^2*(t m)^(-(5/2:ℝ))) :
    let L := Real.sqrt (gradientRate g c γ u₀ high.R high.D)*g.grade^2
    ‖J.symm (stageValue cut t U m-mid m)‖ ≤
      (L*(1+g.grade^4*g.nodeRatio^(5/2:ℝ))+R)*(k t m)^2*(t m)^(-(5/2:ℝ)) := by
  intro L
  let e := err U ref
  have hL : 0 ≤ L := by unfold L; positivity
  have pos (i : ℕ) (hi : 1 ≤ i) (hiN : i ≤ N+2) : 0 < t i := by
    have h := sol.inc 0 (by omega)
    rw [sol.origin] at h
    exact h.trans_le (nodes_mono sol.inc hi hiN)
  have bound (i : ℕ) (hi : 1 ≤ i) (hiN : i ≤ N+2) :
      ‖J.symm (e i)‖ ≤ L*((k t i)^2*(t i)^(-(5/2:ℝ))) :=
    (nodal_gradient_rate sol data high hγ hT small hτ hi hiN).trans_eq (mul_assoc _ _ _)
  let A := g.grade^4*g.nodeRatio^(5/2:ℝ)
  have hA : 0 ≤ A := by
    have hn := g.nodeRatio_pos
    unfold A
    positivity
  have hw : ‖J.symm (stageValue cut t e m)‖ ≤ L*(1+A)*((k t m)^2*(t m)^(-(5/2:ℝ))) := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have ht := pos (n+1) hm hN
    have hv := bound (n+1) hm hN
    by_cases hn : n < 2
    · rw [euler_stage t e hn sol.starts]
      exact hv.trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hL (le_add_of_nonneg_right hA)) (by positivity))
    have hprev := bound n (by omega) (by omega)
    have hnodes := (g.adjacentNodes (n-2) (by omega)).1
    rw [show n-2+3=n+1 by omega,Nat.sub_add_cancel (by omega : 2 ≤ n)] at hnodes
    have hk := g.step_envelope sol.origin sol.inc hN (n-1) (Nat.sub_le _ _)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hk
    have ha : 0 ≤ k t n := sub_nonneg.mpr (nodes_mono sol.inc (Nat.sub_le _ _) (by omega))
    have hshift := adjacent_power (pos n (by omega) (by omega)) ht ha g.nodeRatio_pos hnodes hk
    have hu := hprev.trans (mul_le_mul_of_nonneg_left hshift hL)
    have θ := (weights_bounds cut (sol.time_nonneg (by omega : n ≤ N+2)) (sol.inc n hN)).1
    have hθ : 0 ≤ velocityWeight cut t n := by linarith [θ.1]
    change ‖J.symm (stage (velocityWeight cut t n) (e (n+1)) (e n))‖ ≤
      L*(1+A)*(k t (n+1)^2*(t (n+1))^(-(5/2:ℝ)))
    rw [stage,map_add,map_smul,map_smul]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hθ,
      abs_of_nonneg (sub_nonneg.mpr θ.2)]
    refine (add_le_add ((mul_le_of_le_one_left (norm_nonneg _) θ.2).trans hv)
      ((mul_le_of_le_one_left (norm_nonneg _) (by linarith : 1-velocityWeight cut t n ≤ 1)).trans hu)).trans_eq ?_
    change _ + L*(A*(k t (n+1)^2*(t (n+1))^(-(5/2:ℝ))))=_
    ring
  have hsplit : stageValue cut t U m-mid m =
      stageValue cut t e m + (stageValue cut t ref m-mid m) := by
    unfold e
    rw [stage_sub,sub_add_sub_cancel]
  rw [hsplit,map_add]
  exact ((norm_add_le _ _).trans (add_le_add hw reference)).trans_eq (by unfold A; ring)

end CNSAV.Paper
