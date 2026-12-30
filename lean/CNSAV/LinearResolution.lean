import CNSAV.JointDissipation

/-! The complete linear solution and energy calculation at each interval of a trajectory on a positive partition. -/

namespace CNSAV
open scoped RealInnerProductSpace

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
    {ν γ : ℝ} {J : H ≃L[ℝ] V} {N cut n m : ℕ} {t : ℕ → ℝ} {u₀ : V}
    {B : V →L[ℝ] V →L[ℝ] V} {U P : ℕ → V} {S : ℕ → ℝ}

/-- All assertions for a single step. The old velocity and extrapolation
are fixed before solving the Oseen or shifted Stokes problems. The two
Schur formulas use the scalar and velocity weights separately. -/
def LinearResolution (cut : ℕ) (t : ℕ → ℝ) (ν γ : ℝ) (J : H ≃L[ℝ] V)
    (B : V →L[ℝ] V →L[ℝ] V) (U P : ℕ → V) (S : ℕ → ℝ) (n : ℕ) : Prop :=
  let θ := velocityWeight cut t n
  let k := t (n+1)-t n
  let c := θ*k
  let d := savWeight n*k
  let β := beta γ t n
  let Y := history t U n
  let G := convectionLoad B t U P n
  let Q := stage θ (U (n+1)) (U n)
  let z := scalarStage (savWeight n) (S (n+1)) (S n)
  let L := stokesShift J ν c
  let M := stageSystem L c d γ β G
  (n < cut → ∀ v, L v+c • B Y v=U n ↔ v=P n) ∧
  (cut ≤ n → P n=Y) ∧ Function.Bijective L ∧
  Function.Bijective M ∧ M (Q,z)=(U n,S n) ∧
  (∃ a w, L a=U n ∧ L w=G ∧
    ⟪G,w⟫=‖w‖^2+c*ν*‖J.symm w‖^2 ∧ 0 < 1+d*γ+c*d*β^2*⟪G,w⟫ ∧
    z=(S n+d*β*⟪G,a⟫)/(1+d*γ+c*d*β^2*⟪G,w⟫) ∧ Q=a-(c*β*z) • w ∧
    (n < cut → a=P n+c • w ∧ ⟪G,P n⟫=0 ∧
      z=(S n+c*d*β*⟪G,w⟫)/(1+d*γ+c*d*β^2*⟪G,w⟫) ∧
      Q=P n+(c*(1-β*z)) • w)) ∧
  ‖U (n+1)‖^2+S (n+1)^2-(‖U n‖^2+S n^2)+spentEnergy J ν γ cut t U S n=0

/-- For arbitrary positive increments, solve for both responses using
the same invertible shift. The work term cancels with the scalar test,
giving an equality with both jumps and both dissipation terms. -/
theorem WeightedTrajectory.resolution
    (z : WeightedTrajectory N cut t ν γ u₀ J B U P S) (hν : 0 ≤ ν) (hγ : 0 ≤ γ) (hn : n < N) :
    LinearResolution cut t ν γ J B U P S n := by
  unfold LinearResolution
  intro θ k c d β Y G Q σ L M
  have hb := weights_bounds cut (z.time_nonneg hn.le) (z.inc n hn)
  have hk : 0 < k := sub_pos.mpr (z.inc n hn)
  have hc : 0 ≤ c := mul_nonneg (by linarith only [hb.1.1] : 0 ≤ velocityWeight cut t n) hk.le
  have hd : 0 ≤ d := mul_nonneg (by linarith only [hb.2.1]) hk.le
  refine ⟨?_,fun h => z.extrapolate n h hn,stokesShift_bijective J hc hν,
    stageSystem_bijective hc hd hγ (stokesShift_coercive J hc hν) G β,z.system hn,?_,?_⟩
  · intro h v
    have hp : L (P n)+c • B Y (P n)=U n := z.oseen n h
    exact ⟨fun hv => (unique_predictor J B z.skew hc hν (U n) Y).unique hv hp,
      fun e => e.symm ▸ hp⟩
  · obtain ⟨a,w,ha,hw,hz,hq,hv⟩ := z.responses hν hγ hn
    refine ⟨a,w,ha,hw,?_,hz,hq,hv⟩
    change L w=G at hw
    rw [← hw]
    change ⟪w+(c*ν) • stokesOperator J w,w⟫=_
    rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,stokesOperator_energy]
  · have hs := (z.advance n hn).energy
    dsimp only [ContinuousLinearMap.coe_coe] at hs
    rw [stokesOperator_energy] at hs
    unfold spentEnergy
    dsimp only
    simpa only [add_assoc] using hs

end CNSAV
