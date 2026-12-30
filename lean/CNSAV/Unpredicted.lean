import CNSAV.StartupLoss
import CNSAV.Switch

/-! The comparison scheme in the first-step obstruction. Both
slots of convection are the prescribed history, with two backward
Euler starts and the ordinary CN weights thereafter. -/

namespace CNSAV.StartupLoss
open Paper
open scoped RealInnerProductSpace

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {N i n : ℕ} {t : ℕ → ℝ}
    {τ α A T γ a : ℝ} {u₀ : V} {U : ℕ → V} {S : ℕ → ℝ}

/-- The full unpredicted SAV recurrence on all computed nodes. -/
structure Unpredicted (N : ℕ) (t : ℕ → ℝ) (γ : ℝ) (u₀ : V)
    (J : H ≃L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] V) (U : ℕ → V) (S : ℕ → ℝ) : Prop where
  /-- Initial projected velocity. -/
  initial : U 0=u₀
  /-- Unit initial value of the scalar. -/
  scalar : S 0=1
  /-- The two coupled equations at unit viscosity. -/
  step : ∀ n < N, Step (savWeight n) (savWeight n) (t (n+1)-t n) 1 γ (beta γ t n)
    (stokesOperator J).toLinearMap (B (history t U n) (history t U n)) (U (n+1)) (U n)
      (S (n+1)) (S n)

/-- The comparison scheme can be run on every strictly increasing
grid, including all the refinements selected below. -/
theorem unpredicted_exists [FiniteDimensional ℝ V] (J : H ≃L[ℝ] V)
    (B : V →L[ℝ] V →L[ℝ] V) (u₀ : V) (hγ : 0 ≤ γ)
    (inc : ∀ n < N, t n < t (n+1)) : ∃ U S, Unpredicted N t γ u₀ J B U S := by
  induction N with
  | zero => exact ⟨fun _ => u₀,fun _ => 1,rfl,rfl,fun _ h => by omega⟩
  | succ m ih =>
    obtain ⟨v,s,hv⟩ := ih (fun n hn => inc n (by omega))
    have hw : 0 < savWeight m := by unfold savWeight; split <;> norm_num
    obtain ⟨⟨u,r⟩,h,_⟩ := unique_endpoint J (v m) (B (history t v m) (history t v m))
      (beta γ t m) (s m) hw hw (sub_pos.mpr (inc m (Nat.lt_succ_self m))) zero_le_one hγ
    let U i := if i=m+1 then u else v i
    let S i := if i=m+1 then r else s i
    have hu (i : ℕ) (hi : i ≤ m) : U i=v i := if_neg (by omega)
    have hs (i : ℕ) (hi : i ≤ m) : S i=s i := if_neg (by omega)
    refine ⟨U,S,(hu _ (by omega)).trans hv.initial,(hs _ (by omega)).trans hv.scalar,?_⟩
    intro n hn
    have he : history t U n=history t v n := by
      simp only [history,hu n (by omega),hu (n-1) (by omega)]
    rw [he,hu n (by omega),hs n (by omega)]
    rcases eq_or_lt_of_le (show n ≤ m by omega) with rfl|hlt
    · simpa only [U,S,if_true] using h
    rw [hu _ hlt,hs _ hlt]
    exact hv.step n hlt

variable (grid : Partition N t τ α A T) (sol : Unpredicted (N+2) t (1/T) u₀ J B U S)
include grid sol

/-- The energy at any computed positive index is bounded by the
joint energy remaining immediately after the first step. -/
theorem Unpredicted.after_one (hi : 1 ≤ i) (hi' : i ≤ N+2) :
    ‖U i‖^2+S i^2 ≤ ‖U 1‖^2+S 1^2 := by
  induction i,hi using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    have hw : 1/2 ≤ savWeight n := by unfold savWeight; split <;> norm_num
    exact ((sol.step n hi').nonincrease hw hw (sub_nonneg.mpr (grid.inc n hi').le)
      zero_le_one grid.damping.1.le (by
        intro v
        rw [ContinuousLinearMap.coe_coe,stokesOperator_energy]
        exact sq_nonneg _)).trans (ih (by omega))

/-- The algebraic Schur lower threshold forces a uniform scalar
deficit at every positive node of the comparison trajectory. -/
theorem Unpredicted.loss [FiniteDimensional ℝ V] {w : V}
    (hw : stokesShift J 1 (t 1) w=B u₀ u₀)
    (ha : 0 < a) (ha₁ : a ≤ 1) (mass : ‖u₀‖ ≤ a/4)
    (large : 16*(1+‖u₀‖) ≤ a^2*(t 1*beta (1/T) t 0*Real.sqrt ⟪B u₀ u₀,w⟫))
    (hi : 1 ≤ i) (hi' : i ≤ N+2) : |S i| ≤ a/2 := by
  have first := sol.step 0 (by omega)
  simp only [history,show 0 < 2 from by decide,if_true,savWeight,grid.zero,sub_zero,
    sol.initial,sol.scalar] at first
  exact persistent_loss J (grid.grading.time_pos le_rfl (by omega)) zero_le_one
    grid.damping.1.le (Real.exp_pos _) hw first ha ha₁ mass large
    ((le_add_of_nonneg_left (sq_nonneg _)).trans (sol.after_one grid hi hi'))

end CNSAV.StartupLoss
