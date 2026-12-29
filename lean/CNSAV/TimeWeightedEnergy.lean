import CNSAV.WeightedIdentity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The combined negative-norm and time-weighted velocity estimate for regular steps.
The Stokes operator acts on the discrete solenoidal velocity space. -/
namespace CNSAV.TimeWeightedEnergy

open scoped RealInnerProductSpace BigOperators

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A positive definite stiffness map on the finite-dimensional velocity space
defines the invertible operator used in the negative norm. -/
noncomputable def stokesEquiv [FiniteDimensional ℝ V] (A : V →ₗ[ℝ] V)
    (positive : ∀ u ≠ 0, 0 < ⟪A u,u⟫) : V ≃ₗ[ℝ] V := by
  have inj : Function.Injective A := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr
    (fun u hu => by
      by_contra h
      simpa only [hu, inner_zero_left, lt_irrefl] using positive u h))
  exact LinearEquiv.ofBijective A ⟨inj, LinearMap.injective_iff_surjective.mp inj⟩

/-- The Stokes equivalence acts by the supplied stiffness map. -/
@[simp] theorem stokesEquiv_apply [FiniteDimensional ℝ V] (A : V →ₗ[ℝ] V)
    (positive : ∀ u ≠ 0, 0 < ⟪A u,u⟫) (v : V) :
    stokesEquiv A positive v = A v := rfl

/-- Stage at time nodes `0 < s < t` with current value `x` and previous value `y`. -/
noncomputable def timeStage (s t : ℝ) (x y : V) : V :=
  (t/(t+s)) • x + (s/(t+s)) • y

/-- Squared discrete negative norm for the symmetric positive Stokes operator `A`. -/
noncomputable def negSq (A : V ≃ₗ[ℝ] V) (x : V) : ℝ := ⟪x, A.symm x⟫

/-- Combined velocity energy at time `t` with negative-norm coefficient `C`. -/
noncomputable def energy (A : V ≃ₗ[ℝ] V) (C t : ℝ) (x : V) : ℝ :=
  C*negSq A x + t*‖x‖^2

/-- Test vector for the combined velocity energy divided by twice the time step. -/
noncomputable def test (A : V ≃ₗ[ℝ] V) (C s t : ℝ) (x y : V) : V :=
  C • A.symm (timeStage s t x y) + ((t+s)/2) • timeStage s t x y

/-- Nodal dissipation and time-weighted stage dissipation from the combined test. -/
noncomputable def dissipation (A : V ≃ₗ[ℝ] V) (s t : ℝ) (x y : V) : ℝ :=
  (t-s)/2 * ((t/s)*‖x‖^2 + (s/t)*‖y‖^2) + (t-s)*(t+s)*⟪A (timeStage s t x y), timeStage s t x y⟫

/-- Remaining stage and negative-norm jump dissipation in the exact velocity balance. -/
noncomputable def extra (A : V ≃ₗ[ℝ] V) (C s t : ℝ) (x y : V) : ℝ :=
  C*((t-s)/(t+s))*negSq A (x-y) + (t-s)*(2*C-(t+s)^2/(2*t*s))*‖timeStage s t x y‖^2

/-- A bound `M` on the ratio of consecutive positive time nodes gives the
single coefficient `(M+3)/4` for all regular steps. -/
theorem coefficient_bound {s t M : ℝ} (hs : 0 < s) (hst : s ≤ t) (hM : t/s ≤ M) :
    (t+s)^2/(4*t*s) ≤ (M+3)/4 := by
  have ht := hs.trans_le hst
  have hinv : s/t ≤ 1 := (div_le_iff₀ ht).mpr (by simpa using hst)
  have h : (t+s)^2/(4*t*s) = (t/s+2+s/t)/4 := by
    field_simp [hs.ne', ht.ne']
    ring
  rw [h]
  linarith

private theorem inverse_test (A : V ≃ₗ[ℝ] V)
    (symm : ∀ u v, ⟪A u, v⟫ = ⟪u, A v⟫) {s t : ℝ} (h : t+s ≠ 0) (x y : V) :
    2*⟪x-y, A.symm (timeStage s t x y)⟫ =
      negSq A x - negSq A y + ((t-s)/(t+s))*negSq A (x-y) := by
  have hxy : ⟪y,A.symm x⟫ = ⟪x,A.symm y⟫ := by
    calc
      ⟪y,A.symm x⟫ = ⟪A.symm y,x⟫ := by simpa using symm (A.symm y) (A.symm x)
      _ = ⟪x,A.symm y⟫ := real_inner_comm _ _
  simp only [timeStage, negSq, map_add, map_smul, map_sub, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_right, hxy]
  field_simp [h]
  ring

/-- Pairing the velocity increment and stage diffusion with `test` produces
the exact energy balance. The argument applies to any load in the weak equation. -/
theorem velocity_balance (A : V ≃ₗ[ℝ] V) (symm : ∀ u v, ⟪A u, v⟫ = ⟪u, A v⟫)
    (C : ℝ) {s t : ℝ} (hs : 0 < s) (hst : s < t) (x y : V) :
    let w := timeStage s t x y
    let v := test A C s t x y
    energy A C t x - energy A C s y + dissipation A s t x y + extra A C s t x y =
      2*⟪x-y,v⟫ + 2*(t-s)*⟪A w,v⟫ := by
  have ht := hs.trans hst
  have hsum := (add_pos ht hs).ne'
  let w := timeStage s t x y
  have hdiff : ⟪A w,A.symm w⟫ = ‖w‖^2 := by
    rw [symm, A.apply_symm_apply, real_inner_self_eq_norm_sq]
  dsimp only
  change _ = 2*⟪x-y,test A C s t x y⟫ + 2*(t-s)*⟪A w,test A C s t x y⟫
  rw [test]
  change _ = 2*⟪x-y,C • A.symm w + ((t+s)/2) • w⟫ +
    2*(t-s)*⟪A w,C • A.symm w + ((t+s)/2) • w⟫
  simp only [inner_add_right, real_inner_smul_right, hdiff]
  dsimp only [energy, dissipation, extra]
  have hw : (t+s) • timeStage s t x y=t • x+s • y := by
    rw [timeStage,smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ hsum,mul_div_cancel₀ _ hsum]
  linear_combination -C * inverse_test A symm hsum x y - Weights.first_power hs hst.le x y _ hw

/-- Bounds the combined energy at the right endpoint of a regular step.
The right-hand side uses the momentum load in the same step's weak equation
with the time step already multiplied through. -/
theorem velocity_step (A : V ≃ₗ[ℝ] V) (symm : ∀ u v, ⟪A u, v⟫ = ⟪u, A v⟫)
    (pos : ∀ u, 0 ≤ ⟪A u,u⟫) {C s t : ℝ} (hs : 0 < s) (hst : s < t)
    (hC : (t+s)^2/(4*t*s) ≤ C) (x y : V) (F : V →ₗ[ℝ] ℝ)
    (momentum : ∀ v, ⟪x-y,v⟫+(t-s)*⟪A (timeStage s t x y),v⟫ = (t-s)*F v) :
    energy A C t x - energy A C s y + dissipation A s t x y ≤
      2*(t-s)*F (test A C s t x y) := by
  have ht := hs.trans hst
  have hCt : (t+s)^2/(2*t*s) ≤ 2*C := by
    have hd : 0 < 4*t*s := by positivity
    have he : 0 < 2*t*s := by positivity
    rw [div_le_iff₀ hd] at hC
    rw [div_le_iff₀ he]
    convert hC using 1
    ring
  have hneg : 0 ≤ negSq A (x-y) := by
    simpa only [negSq, A.apply_symm_apply] using pos (A.symm (x-y))
  have hx : 0 ≤ extra A C s t x y := by
    unfold extra
    have hC₀ : 0 ≤ C := le_trans (by positivity) hC
    exact add_nonneg (mul_nonneg (mul_nonneg hC₀ (div_nonneg (sub_nonneg.mpr hst.le)
      (add_pos ht hs).le)) hneg)
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr hst.le) (sub_nonneg.mpr hCt)) (sq_nonneg _))
  have hb := velocity_balance A symm C hs hst x y
  dsimp only at hb
  linarith only [hb, hx, momentum (test A C s t x y)]

/-- Telescopes the velocity estimate on `N` consecutive regular intervals.
The initial entry `t 0` is the positive node just before these intervals. -/
theorem velocity_prefix (A : V ≃ₗ[ℝ] V) (symm : ∀ u v, ⟪A u,v⟫ = ⟪u,A v⟫)
    (pos : ∀ u, 0 ≤ ⟪A u,u⟫) (C : ℝ) (N : ℕ) (t : ℕ → ℝ) (e : ℕ → V)
    (F : ℕ → V →ₗ[ℝ] ℝ)
    (hs : ∀ i < N, 0 < t i) (ht : ∀ i < N, t i < t (i+1))
    (hC : ∀ i < N, (t (i+1)+t i)^2/(4*t (i+1)*t i) ≤ C)
    (momentum : ∀ i < N, ∀ v, ⟪e (i+1)-e i, v⟫ +
      (t (i+1)-t i)*⟪A (timeStage (t i) (t (i+1)) (e (i+1)) (e i)),v⟫ =
      (t (i+1)-t i)*F i v) :
    energy A C (t N) (e N) + (∑ i ∈ Finset.range N,
      dissipation A (t i) (t (i+1)) (e (i+1)) (e i)) ≤
        energy A C (t 0) (e 0) + ∑ i ∈ Finset.range N,
          2*(t (i+1)-t i)*F i (test A C (t i) (t (i+1)) (e (i+1)) (e i)) := by
  have h := Finset.sum_le_sum (s := Finset.range N) (fun i hi =>
    let hi := Finset.mem_range.mp hi
    velocity_step A symm pos (hs i hi) (ht i hi) (hC i hi) _ _ (F i) (momentum i hi))
  rw [Finset.sum_add_distrib, Finset.sum_range_sub (fun i => energy A C (t i) (e i))] at h
  linarith only [h]

end CNSAV.TimeWeightedEnergy
