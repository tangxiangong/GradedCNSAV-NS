import CNSAV.ResponseFormulas

/-! Cumulative dissipation from the two independently weighted jump terms. -/

namespace CNSAV
open scoped RealInnerProductSpace
variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {c d γ β θ ϑ k ν s prev : ℝ} {old G u P a w : V} {J : H ≃L[ℝ] V}
    {L : V →ₗ[ℝ] V}
variable [CompleteSpace V] {N cut n m : ℕ} {t : ℕ → ℝ} {u₀ : V}
  {B : V →L[ℝ] V →L[ℝ] V} {U Y : ℕ → V} {S : ℕ → ℝ}
  (sol : WeightedTrajectory N cut t ν γ u₀ J B U Y S)
include sol

/-- Dropping both nonnegative jumps gives the cumulative bound for
the actual velocity test and the actual scalar test on each step. -/
theorem WeightedTrajectory.dissipation (hm : m ≤ N) :
    ‖U m‖^2+(S m)^2+2*∑ n ∈ Finset.range m, (t (n+1)-t n)*
      (ν*‖J.symm (stage (velocityWeight cut t n) (U (n+1)) (U n))‖^2+
        γ*(scalarStage (savWeight n) (S (n+1)) (S n))^2) ≤ ‖u₀‖^2+1 := by
  rw [← sol.energy_sum hm,Finset.mul_sum]
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro n hn
  have hn' := (Finset.mem_range.mp hn).trans_le hm
  obtain ⟨hθ,hϑ⟩ := weights_bounds cut (sol.time_nonneg hn'.le) (sol.inc n hn')
  have hj : 0 ≤ 2*velocityWeight cut t n-1 := by linarith [hθ.1]
  have hz : 0 ≤ 2*savWeight n-1 := by linarith [hϑ.1]
  unfold spentEnergy
  dsimp only
  rw [← mul_assoc]
  exact le_add_of_nonneg_left (add_nonneg (mul_nonneg hj (sq_nonneg _))
    (mul_nonneg hz (sq_nonneg _)))

end CNSAV
