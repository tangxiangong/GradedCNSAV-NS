import CNSAV.Unpredicted

/-! Uniqueness of the unpredicted comparison at all computed times. -/

namespace CNSAV.StartupLoss
open Paper
open scoped RealInnerProductSpace

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {N i n : ℕ} {t : ℕ → ℝ}
    {τ α A T γ a : ℝ} {u₀ : V} {U : ℕ → V} {S : ℕ → ℝ}

variable [FiniteDimensional ℝ V] {U' : ℕ → V} {S' : ℕ → ℝ}

/-- Solutions of the comparison scheme agree at all computed endpoints
on any increasing partition. Both Euler steps use identical unit weights. -/
theorem Unpredicted.unique (z : Unpredicted N t γ u₀ J B U S)
    (z' : Unpredicted N t γ u₀ J B U' S') (hγ : 0 ≤ γ)
    (inc : ∀ n < N, t n < t (n+1)) (n : ℕ) (hn : n ≤ N) :
    U n=U' n ∧ S n=S' n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact ⟨z.initial.trans z'.initial.symm,z.scalar.trans z'.scalar.symm⟩
    | succ n =>
      have h₀ := ih n (by omega) (by omega)
      have h₁ := ih (n-1) (by omega) (by omega)
      have hist : history t U n=history t U' n := by
        simp only [history,h₀.1,h₁.1]
      have eq := z.step n hn
      rw [hist,h₀.1,h₀.2] at eq
      have hw : 0 < savWeight n := by unfold savWeight; split <;> norm_num
      have hu := unique_endpoint J (U' n) (B (history t U' n) (history t U' n))
        (beta γ t n) (S' n) hw hw (sub_pos.mpr (inc n hn)) zero_le_one hγ
      have h : (U (n+1),S (n+1))=(U' (n+1),S' (n+1)) := hu.unique eq (z'.step n hn)
      exact Prod.mk.inj h

end CNSAV.StartupLoss
