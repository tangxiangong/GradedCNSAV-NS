import CNSAV.LinearAdvance

/-! The two linear solution procedures on any partition, with separate stage weights and the same scalar recurrence. -/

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

/-- For the computed history the pair of actual stages solves a
single block linear system with right-hand side (U n, S n). -/
theorem WeightedTrajectory.system (hn : n < N) :
    let θ := velocityWeight cut t n
    let k := t (n+1)-t n
    let G := convectionLoad B t U Y n
    stageSystem (stokesShift J ν (θ*k)) (θ*k) (savWeight n*k) γ (beta γ t n) G
      (stage θ (U (n+1)) (U n),scalarStage (savWeight n) (S (n+1)) (S n))=(U n,S n) := by
  have hb := weights_bounds cut (sol.time_nonneg hn.le) (sol.inc n hn)
  exact (stageSystem_iff _).mpr ((step_iff_stage (by linarith [hb.1.1])
    (by linarith [hb.2.1])).mp (sol.advance n hn))

variable [FiniteDimensional ℝ V] (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
include hν hγ

/-- At every step the two Stokes responses share the same
invertible operator and the scalar denominator is positive. -/
theorem WeightedTrajectory.responses (hn : n < N) :
    let θ := velocityWeight cut t n
    let k := t (n+1)-t n
    let c := θ*k
    let d := savWeight n*k
    let β := beta γ t n
    let G := convectionLoad B t U Y n
    let Q := stage θ (U (n+1)) (U n)
    let z := scalarStage (savWeight n) (S (n+1)) (S n)
    ∃ a w, stokesShift J ν c a=U n ∧ stokesShift J ν c w=G ∧
      0 < 1+d*γ+c*d*β^2*⟪G,w⟫ ∧
      z=(S n+d*β*⟪G,a⟫)/(1+d*γ+c*d*β^2*⟪G,w⟫) ∧ Q=a-(c*β*z) • w ∧
      (n < cut → a=Y n+c • w ∧ ⟪G,Y n⟫=0 ∧
        z=(S n+c*d*β*⟪G,w⟫)/(1+d*γ+c*d*β^2*⟪G,w⟫) ∧
        Q=Y n+(c*(1-β*z)) • w) := by
  intro θ k c d β G Q z
  have hb := weights_bounds cut (sol.time_nonneg hn.le) (sol.inc n hn)
  have hk : 0 < k := sub_pos.mpr (sol.inc n hn)
  have hc : 0 ≤ c := mul_nonneg (by linarith only [hb.1.1] : 0 ≤ velocityWeight cut t n) hk.le
  have hd : 0 ≤ d := mul_nonneg (by linarith only [hb.2.1]) hk.le
  have hh : StageEquations (stokesShift J ν c) c d γ β (U n) G (S n) (Q,z) :=
    (stageSystem_iff _).mp (sol.system hn)
  obtain ⟨inj,sur⟩ := stokesShift_bijective J hc hν
  obtain ⟨a,ha⟩ := sur (U n)
  obtain ⟨w,hw⟩ := sur G
  have hp := stokesShift_coercive J hc hν
  obtain ⟨hz,hq⟩ := (sav_elimination _ _ _ _ _ _ _ _ _ _ hc hd hγ hp inj ha hw _).mp hh
  have hgw := (stokesShift_response_pairing J hc hν hw).1
  refine ⟨a,w,ha,hw,by positivity,hz,hq,?_⟩
  intro ht
  have hg : ⟪G,Y n⟫=0 := sol.skew _ _
  have hpred : stokesShift J ν c (Y n)+c • G=U n := sol.oseen n ht
  exact ⟨inj (ha.trans (oseen_response J hc hν hpred hw hg).1.symm),hg,
    (predicted_elimination hc hd hγ hp inj hpred hw hg hh).2⟩

end CNSAV
