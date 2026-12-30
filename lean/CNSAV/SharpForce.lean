import CNSAV.NonlinearWeights
import CNSAV.SharpLoad

/-! The two Oseen force inequalities with the original factors and the actual previous maximum. -/

namespace CNSAV.Paper
open scoped RealInnerProductSpace BigOperators
open LocalLoad DiscreteInitial

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {N n cut : ℕ} {t : ℕ → ℝ} {τ α K R C p γ a b ρ δ ε : ℝ}
    {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {Z : Seminorm ℝ V}
    {L D : V →ₗ[ℝ] V} {u₀ : V} {u : ℝ → V} {U P : ℕ → V} {S : ℕ → ℝ}

/-- Maximum of the already computed weighted high norms squared,
omitting the initial value, on a nonempty prefix of length n. -/
noncomputable def oldMaximum (M : ℕ → ℝ) (n : ℕ) (lo : 1 ≤ n) :=
  (Finset.range n).sup' ⟨0,Finset.mem_range.mpr lo⟩ (fun i => M (i+1))

/-- For the extrapolation of the computed fields, the initial datum
does not enter the maximum, even at the second Euler step. -/
theorem maximum_history (g : Grid N t τ α)
    (sol : WeightedTrajectory (N+2) cut t 1 γ u₀ J B U P S)
    (init : ‖u₀‖^2 ≤ R) (hγ : 0 ≤ γ) (sp : Fractional J B Z L D p K)
    (hN : 0 < N) (lo : 1 ≤ n) (hi : n < cut) :
    t (n+1)*(Z (history t U n))^2 ≤
      oldCost g K R p*(oldMaximum (highEnergy L p cut t U) n lo)^(1/p) := by
  apply local_history sol init hγ g sp hN lo hi
  intro i hi hi'
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  exact Finset.le_sup' (fun j => highEnergy L p cut t U (j+1)) (Finset.mem_range.mpr hi')

/-- The actual load of the numerical sequence, with the sign dictated
by the positive discrete Stokes operator, on any computed interval. -/
theorem velocity_load (sol : WeightedTrajectory N cut t 1 γ u₀ J B U P S)
    (hi : n < N) :
    linearLoad J cut t U n=velocityForce B γ t S U P n := by
  apply linearLoad_eq (sol.inc n hi)
  have h := (sol.advance n hi).momentum
  simp only [mul_one,ContinuousLinearMap.coe_coe] at h
  simp only [stageValue,Nat.add_sub_cancel,velocityForce,neg_smul,smul_neg,
    smul_smul,← mul_assoc]
  exact eq_neg_of_add_eq_zero_left h

/-- Bound the true force first by the conforming supremum and gradient
times the high norms of the two shifted fields Q and v. Then use the
previous maximum and the two adjacent energies. This applies on every
regular Oseen interval regardless of the step size. -/
theorem sharp_force [FiniteDimensional ℝ V] (g : Grid N t τ α)
    (sol : WeightedTrajectory (N+2) cut t 1 γ u₀ J B U P S)
    (init : ‖u₀‖^2 ≤ R) (hγ : 0 ≤ γ) (hT : γ*t (N+2) ≤ 1)
    (sp : Fractional J B Z L D p K) (hN : 0 < N) (lo : 2 ≤ n) (hn : n < cut)
    {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ Z (history t U n))
    (prod : ∀ w, ‖D (B (history t U n) w)‖ ≤ K*z*‖L w‖) :
    let M := highEnergy L p cut t U
    let δ := oldMaximum M n (by omega)
    let k := t (n+1)-t n
    let Y := history t U n
    let Q := stageValue cut t U (n+1)
    let F := linearLoad J cut t U n
    let C := productFactor K R
    ∃ v : V, stokesShift J 1 (velocityWeight cut t n*k) v=U n ∧
      F= -(B Y Q+SAV.deviation γ t S n • B Y v) ∧
      k*t (n+1)^p*‖D F‖^2 ≤ C*k*t (n+1)^p*z^2*(‖L Q‖^2+‖L v‖^2) ∧
      C*k*t (n+1)^p*z^2*(‖L Q‖^2+‖L v‖^2) ≤
        3*C*g.nodeRatio^p*oldCost g K R p*relStep t n*δ^(1/p)*(M (n+1)+M n) := by
  intro M δ k Y Q F C
  have hi := hn.trans_le sol.last
  have inc := sol.inc n hi
  have hs := sol.time_nonneg hi.le
  have ht := hs.trans_lt inc
  have hk : 0 ≤ k := (sub_pos.mpr inc).le
  obtain ⟨v,hv,hload⟩ := predicted_load sol hn
  have hF : F= -(B Y Q+SAV.deviation γ t S n • B Y v) := by
    unfold F
    rw [velocity_load sol hi,velocityForce,neg_smul,
      show beta γ t n*scalarStage (savWeight n) (S (n+1)) (S n)=
        1+SAV.deviation γ t S n by unfold SAV.deviation; ring,hload]
  refine ⟨v,hv,hF,?_,?_⟩
  · have hf : ‖D F‖ ≤ K*z*‖L Q‖+|SAV.deviation γ t S n| *(K*z*‖L v‖) := by
      rw [hF,map_neg,norm_neg,map_add,map_smul]
      apply (norm_add_le _ _).trans
      rw [norm_smul,Real.norm_eq_abs]
      exact add_le_add (prod Q) (mul_le_mul_of_nonneg_left (prod v) (abs_nonneg _))
    have h := two_products (zero_le_one.trans sp.one) (abs_nonneg _) hz
      (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hf (multiplier sol init hγ hT hi).2
    exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ k*t (n+1)^p)).trans_eq
      (by unfold C; ring)
  · have ratio : t (n+1) ≤ g.nodeRatio*t n := by
      obtain ⟨j,rfl⟩ : ∃ j, n=j+2 := ⟨n-2,by omega⟩
      exact (g.adjacentNodes j (by omega)).1
    have hM : M (n+1)+M n=t (n+1)^p*‖L (U (n+1))‖^2+t n^p*‖L (U n)‖^2 := by
      simp only [M,highEnergy,clipped,min_eq_left (show n+1 ≤ cut from hn),min_eq_left hn.le]
    have h₁ : ‖L Q‖ ≤ ‖L (U (n+1))‖+‖L (U n)‖ :=
      stage_linear _ _ _ (weights_bounds cut hs inc).1
    have h₂ := sp.toPowerScale.contract (shift_positive cut hs inc).le hv
    have hZ := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hz' 2) ht.le).trans
      (maximum_history g sol init hγ sp hN (by omega) hn)
    exact nonlinear_weights ht hs hk g.nodeRatio_pos (zero_lt_one.trans sp.lower).le
      ratio (by unfold C productFactor; positivity) (norm_nonneg _) (norm_nonneg _) h₁ h₂ hM hZ

end CNSAV.Paper
