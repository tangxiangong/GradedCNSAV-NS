import CNSAV.TimeWeightedStep
import Mathlib.Tactic.Module

/-! Direct inner-product proof of shifted Stokes contraction. The argument
uses the original linear operator and the actual weighted stages. -/
namespace CNSAV.DirectStokes

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The shifted mass vector `(I+t A)u` at time `t`. -/
noncomputable def shifted (A : V →ₗ[ℝ] V) (t : ℝ) (u : V) : V :=
  u+t • A u

private theorem diff_sum_pair (u v : V) : ⟪u-v,u+v⟫ = ‖u‖^2-‖v‖^2 := by
  simp only [inner_add_right,inner_sub_left,real_inner_self_eq_norm_sq,real_inner_comm v u]
  ring

/-- At a regular step the difference and sum of the shifted endpoints
can be written in terms of the stage and its first two Stokes images. -/
theorem regular_shift_balance (A : V →ₗ[ℝ] V) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s < t) (u v : V)
    (step : u-v+(t-s) • A (stage (t/(t+s)) u v) = 0) :
    let W := stage (t/(t+s)) u v
    shifted A t u-shifted A s v =
      (-(2*s*t*(t-s)/(t+s))) • A (A W) ∧
    shifted A t u+shifted A s v =
      (2:ℝ) • W+(t+s+(t-s)^2/(t+s)) • A W := by
  let W := stage (t/(t+s)) u v
  let d := u-v
  have ht := hs.trans_lt hst
  have hden : t+s ≠ 0 := (add_pos_of_pos_of_nonneg ht hs).ne'
  have hstep : d = (-(t-s)) • A W := by
    rw [neg_smul]
    have h : d+(t-s) • A W = 0 := step
    rw [← zero_sub ((t-s) • A W), ← h, add_sub_cancel_right]
  have hdiff : shifted A t u-shifted A s v =
      d+(t-s) • A W+(2*s*t/(t+s)) • A d := by
    dsimp only [shifted,d,W,stage]
    simp only [map_add,map_sub,map_smul]
    match_scalars <;> field_simp [hden] <;> ring
  have hsum : shifted A t u+shifted A s v =
      (2:ℝ) • W-((t-s)/(t+s)) • d+(t+s) • A W := by
    dsimp only [shifted,d,W,stage]
    simp only [map_add,map_smul]
    match_scalars <;> field_simp [hden] <;> ring
  constructor
  · rw [hdiff,hstep,map_smul]
    match_scalars
    all_goals (field_simp [hden]; try ring)
  · rw [hsum,hstep]
    match_scalars
    all_goals (field_simp [hden]; try ring)

/-- On a regular step the shifted mass norm contracts by positivity and
symmetry of the Stokes form. -/
theorem regular_contraction (A : V →ₗ[ℝ] V) (symm : ∀ u v, ⟪A u,v⟫ = ⟪u,A v⟫)
    (pos : ∀ u, 0 ≤ ⟪A u,u⟫) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (u v : V)
    (step : u-v+(t-s) • A (stage (t/(t+s)) u v) = 0) :
    ‖shifted A t u‖ ≤ ‖shifted A s v‖ := by
  let W := stage (t/(t+s)) u v
  have ht := hs.trans_lt hst
  have hk := sub_nonneg.mpr hst.le
  let c := 2*s*t*(t-s)/(t+s)
  let b := t+s+(t-s)^2/(t+s)
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hdiff : shifted A t u-shifted A s v = (-c) • A (A W) :=
    (regular_shift_balance A hs hst u v step).1
  have hsum : shifted A t u+shifted A s v = (2:ℝ) • W+b • A W :=
    (regular_shift_balance A hs hst u v step).2
  have h : ⟪shifted A t u-shifted A s v,shifted A t u+shifted A s v⟫ ≤ 0 := by
    rw [hdiff,hsum,real_inner_smul_left,inner_add_right,
      real_inner_smul_right,real_inner_smul_right,symm (A W) W,real_inner_self_eq_norm_sq]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc)
      (add_nonneg (by positivity) (mul_nonneg hb (pos (A W))))
  rw [diff_sum_pair] at h
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_nonpos.mp h)

/-- A backward Euler step adds the nonnegative Stokes-square correction
to the old shifted vector. Thus the same contraction holds at startup. -/
theorem euler_contraction (A : V →ₗ[ℝ] V) (symm : ∀ u v, ⟪A u,v⟫ = ⟪u,A v⟫)
    (pos : ∀ u, 0 ≤ ⟪A u,u⟫) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (u v : V)
    (step : u-v+(t-s) • A u = 0) :
    ‖shifted A t u‖ ≤ ‖shifted A s v‖ := by
  have ht := hs.trans_lt hst
  have hk := sub_nonneg.mpr hst.le
  have old : u+(t-s) • A u = v := by
    apply eq_of_sub_eq_zero
    convert step using 1
    abel
  have h : shifted A s v = shifted A t u+(s*(t-s)) • A (A u) := by
    rw [← old]
    simp only [shifted,map_add,map_smul]
    module
  have hinner : 0 ≤ ⟪shifted A t u,A (A u)⟫ := by
    simp only [shifted,inner_add_left,real_inner_smul_left,← symm u (A u),
      real_inner_self_eq_norm_sq]
    rw [real_inner_comm (A (A u)) (A u)]
    exact add_nonneg (sq_nonneg _) (mul_nonneg ht.le (pos (A u)))
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [h,norm_add_sq_real,real_inner_smul_right]
  have hcross := mul_nonneg (mul_nonneg hs hk) hinner
  nlinarith only [hcross,sq_nonneg ‖(s*(t-s)) • A (A u)‖]

/-- The shifted norm controls both the mass norm and the time times the
Stokes norm. -/
theorem shifted_lower (A : V →ₗ[ℝ] V) (pos : ∀ u, 0 ≤ ⟪A u,u⟫)
    {t : ℝ} (ht : 0 ≤ t) (u : V) :
    ‖u‖ ≤ ‖shifted A t u‖ ∧ t*‖A u‖ ≤ ‖shifted A t u‖ := by
  have h : ‖shifted A t u‖^2 = ‖u‖^2+2*t*⟪A u,u⟫+(t*‖A u‖)^2 := by
    rw [shifted,norm_add_sq_real,real_inner_smul_right,real_inner_comm u (A u),
      norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
    ring
  have hcross := mul_nonneg ht (pos u)
  constructor
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    nlinarith only [h,hcross,sq_nonneg (t*‖A u‖)]
  · apply (sq_le_sq₀ (mul_nonneg ht (norm_nonneg _)) (norm_nonneg _)).mp
    nlinarith only [h,hcross,sq_nonneg ‖u‖]

/-- Accumulate shifted contraction along the actual time-weighted trajectory,
including the two backward Euler steps. -/
theorem trajectory_contraction (A : V →ₗ[ℝ] V) (symm : ∀ u v, ⟪A u,v⟫ = ⟪u,A v⟫)
    (pos : ∀ u, 0 ≤ ⟪A u,u⟫) (t : ℕ → ℝ) (u : ℕ → V) (n : ℕ)
    (origin : t 0 = 0) (inc : ∀ i < n, t i < t (i+1))
    (step : ∀ i < n, u (i+1)-u i+(t (i+1)-t i) •
      A (stage (weightedTheta t i) (u (i+1)) (u i)) = 0) :
    ‖shifted A (t n) (u n)‖ ≤ ‖u 0‖ := by
  have nonneg (i : ℕ) (hi : i ≤ n) : 0 ≤ t i := by
    induction i with
    | zero => exact origin.ge
    | succ i ih => exact (ih (by omega)).trans (inc i (by omega)).le
  have pref (i : ℕ) (hi : i ≤ n) : ‖shifted A (t i) (u i)‖ ≤ ‖u 0‖ := by
    induction i with
    | zero => simp only [shifted,origin,zero_smul,add_zero,le_refl]
    | succ i ih =>
      have hi' : i < n := by omega
      have hstep := step i hi'
      have hs := nonneg i hi'.le
      have ht := inc i hi'
      have h : ‖shifted A (t (i+1)) (u (i+1))‖ ≤ ‖shifted A (t i) (u i)‖ := by
        by_cases init : i < 2
        · simp only [weightedTheta,if_pos init,stage,one_smul,sub_self,zero_smul,add_zero] at hstep
          exact euler_contraction A symm pos hs ht _ _ hstep
        · simp only [weightedTheta,if_neg init] at hstep
          exact regular_contraction A symm pos hs ht _ _ hstep
      exact h.trans (ih hi'.le)
  exact pref n le_rfl

/-- The actual homogeneous discrete Stokes trajectory smooths its mass
datum by one Stokes power at every positive node, with no spectral
decomposition or mesh bound. -/
theorem time_weighted_smoothing {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [CompleteSpace V] (J : H ≃L[ℝ] V) (t : ℕ → ℝ) (u : ℕ → V)
    {n : ℕ} (hn : 0 < n) (origin : t 0 = 0) (inc : ∀ i < n, t i < t (i+1))
    (step : ∀ i < n, u (i+1)-u i+(t (i+1)-t i) •
      stokesOperator J (stage (weightedTheta t i) (u (i+1)) (u i)) = 0) :
    ‖u n‖ ≤ ‖u 0‖ ∧ t n*‖stokesOperator J (u n)‖ ≤ ‖u 0‖ := by
  let A := (stokesOperator J).toLinearMap
  have symm : ∀ u v, ⟪A u,v⟫ = ⟪u,A v⟫ := stokesOperator_symmetric J
  have pos : ∀ u, 0 ≤ ⟪A u,u⟫ := by
    intro u
    rw [show ⟪A u,u⟫ = ‖J.symm u‖^2 from stokesOperator_energy J u]
    exact sq_nonneg _
  have nonneg (i : ℕ) (hi : i ≤ n) : 0 ≤ t i := by
    induction i with
    | zero => exact origin.ge
    | succ i ih => exact (ih (by omega)).trans (inc i (by omega)).le
  have ht : 0 < t n := by
    cases n with
    | zero => omega
    | succ i => exact (nonneg i (by omega)).trans_lt (inc i (by omega))
  have lower := shifted_lower A pos ht.le (u n)
  have upper := trajectory_contraction A symm pos t u n origin inc step
  exact ⟨lower.1.trans upper,lower.2.trans upper⟩

end CNSAV.DirectStokes
