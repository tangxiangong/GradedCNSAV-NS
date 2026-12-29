import CNSAV.TimeWeightedStep
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Existence, uniqueness at all computed indices and the cumulative
joint energy law. No hypothesis on the grading is needed in this file. -/
namespace CNSAV
open scoped RealInnerProductSpace BigOperators

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The two stage averages determine exactly one endpoint pair. -/
theorem unique_endpoint [FiniteDimensional ℝ V] (J : H ≃L[ℝ] V) (old G : V)
    {θ ϑ k ν γ : ℝ} (β prev : ℝ) (hθ : 0 < θ) (hϑ : 0 < ϑ)
    (hk : 0 < k) (hν : 0 ≤ ν) (hγ : 0 ≤ γ) :
    ∃! y : V × ℝ, Step θ ϑ k ν γ β (stokesOperator J).toLinearMap G y.1 old y.2 prev := by
  have hc := mul_nonneg hθ.le hk.le
  have hd := mul_nonneg hϑ.le hk.le
  obtain ⟨⟨Q,q⟩,hQ,unique⟩ :=
    unique_stage (stokesShift J ν (θ*k)) _ _ γ β prev old G hc hd hγ
      (stokesShift_coercive J hc hν)
  let u := θ⁻¹ • (Q-(1-θ) • old)
  let s := (q-(1-ϑ)*prev)/ϑ
  have hu : stage θ u old=Q := by
    rw [stage,show u=θ⁻¹ • (Q-(1-θ) • old) from rfl,smul_inv_smul₀ hθ.ne',sub_add_cancel]
  have hs : scalarStage ϑ s prev=q := by
    unfold scalarStage s
    rw [mul_div_cancel₀ _ hϑ.ne',sub_add_cancel]
  refine ⟨(u,s),(step_iff_stage hθ hϑ).mpr ?_,?_⟩
  · dsimp only
    rw [hu,hs]
    exact hQ
  · rintro ⟨v,r⟩ h
    have pair := unique (stage θ v old,scalarStage ϑ r prev) ((step_iff_stage hθ hϑ).mp h)
    have hv := (Prod.mk.inj pair).1.trans hu.symm
    have hr := (Prod.mk.inj pair).2.trans hs.symm
    exact Prod.ext (smul_right_injective V hθ.ne' (add_right_cancel hv))
      (mul_left_cancel₀ hϑ.ne' (add_right_cancel hr))

/-- One step takes a known advecting velocity Y and returns the predictor
and the two new endpoint values. -/
def Update (J : H ≃L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] V) (t : ℕ → ℝ) (cut n : ℕ)
    (ν γ : ℝ) (old Y : V) (prev : ℝ) (x : V × V × ℝ) : Prop :=
  let θ := velocityWeight cut t n
  let k := t (n+1)-t n
  (if n < cut then stokesShift J ν (θ*k) x.1+(θ*k) • B Y x.1=old else x.1=Y) ∧
    Step θ (savWeight n) k ν γ (beta γ t n) (stokesOperator J).toLinearMap
      (B Y x.1) x.2.1 old x.2.2 prev

/-- Both the linear prediction and the following SAV equations have
unique solutions at every admissible step. -/
theorem unique_update [FiniteDimensional ℝ V] (J : H ≃L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] V)
    (skew : ∀ y v, ⟪B y v,v⟫=0) (cut : ℕ) {n : ℕ} {t : ℕ → ℝ}
    {ν γ : ℝ} (hν : 0 ≤ ν) (hγ : 0 ≤ γ) (hs : 0 ≤ t n) (ht : t n < t (n+1))
    (old Y : V) (prev : ℝ) :
    ∃! x, Update J B t cut n ν γ old Y prev x := by
  have hb := weights_bounds cut hs ht
  have hθ : 0 < velocityWeight cut t n := by linarith [hb.1.1]
  have hϑ : 0 < savWeight n := by linarith [hb.2.1]
  have hk := sub_pos.mpr ht
  let c := velocityWeight cut t n*(t (n+1)-t n)
  have pred : ∃! P : V, if n < cut then stokesShift J ν c P+c • B Y P=old else P=Y := by
    by_cases h : n < cut
    · simp only [if_pos h]
      exact unique_predictor J B skew (mul_nonneg hθ.le hk.le) hν old Y
    · simp only [if_neg h]
      exact ⟨Y,rfl,fun _ h => h⟩
  obtain ⟨P,hp,up⟩ := pred
  obtain ⟨x,hx,ux⟩ := unique_endpoint J old (B Y P) (beta γ t n) prev hθ hϑ hk hν hγ
  refine ⟨(P,x),⟨hp,hx⟩,?_⟩
  rintro ⟨Q,y⟩ ⟨hQ,hy⟩
  have he := up Q hQ
  subst Q
  exact Prod.ext rfl (ux y hy)

variable {N cut : ℕ} {t : ℕ → ℝ} {ν γ : ℝ} {u₀ : V}
    {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {U P U' P' : ℕ → V} {S S' : ℕ → ℝ}

omit [CompleteSpace V] in
private theorem past_history (n : ℕ) (t : ℕ → ℝ) (U U' : ℕ → V)
    (past : ∀ i ≤ n, U i=U' i) : history t U n=history t U' n := by
  simp only [history,past n le_rfl,past (n-1) (Nat.sub_le _ _)]

/-- A complete trajectory exists on an arbitrary increasing partition.
Only the values already computed are used to extend the trajectory. -/
theorem exists_trajectory [FiniteDimensional ℝ V] (J : H ≃L[ℝ] V)
    (B : V →L[ℝ] V →L[ℝ] V) (skew : ∀ y v, ⟪B y v,v⟫=0)
    (u₀ : V) (hν : 0 ≤ ν) (hγ : 0 ≤ γ) (hc : 2 ≤ cut) (hl : cut ≤ N)
    (zero : t 0=0) (inc : ∀ n < N, t n < t (n+1)) :
    ∃ U P S, WeightedTrajectory N cut t ν γ u₀ J B U P S := by
  have nonneg (m : ℕ) (hm : m ≤ N) : 0 ≤ t m := by
    induction m with
    | zero => exact zero.ge
    | succ m ih => exact (ih (by omega)).trans (inc m hm).le
  have partialSolution (m : ℕ) (hm : m ≤ N) :
      ∃ (U P : ℕ → V) (S : ℕ → ℝ), U 0=u₀ ∧ S 0=1 ∧ ∀ n < m, Update J B t cut n ν γ (U n)
        (history t U n) (S n) (P n,U (n+1),S (n+1)) := by
    induction m with
    | zero => exact ⟨fun _ => u₀,fun _ => 0,fun _ => 1,rfl,rfl,fun n hn => by omega⟩
    | succ m ih =>
      obtain ⟨v,p,s,hv,hs,prev⟩ := ih (by omega)
      obtain ⟨⟨Y,u,r⟩,h,_⟩ := unique_update J B skew cut hν hγ (nonneg m (by omega))
        (inc m hm) (v m) (history t v m) (s m)
      let V₁ i := if i=m+1 then u else v i
      let P₁ i := if i=m then Y else p i
      let S₁ i := if i=m+1 then r else s i
      have vu (i : ℕ) (hi : i ≤ m) : V₁ i=v i := if_neg (by omega)
      have su (i : ℕ) (hi : i ≤ m) : S₁ i=s i := if_neg (by omega)
      refine ⟨V₁,P₁,S₁,(vu 0 (by omega)).trans hv,(su 0 (by omega)).trans hs,?_⟩
      intro n hn
      have hn' : n ≤ m := by omega
      rw [vu n hn',su n hn',past_history n t V₁ v (fun i hi => vu i (hi.trans hn'))]
      rcases eq_or_lt_of_le hn' with he | he
      · subst n
        simpa only [V₁,P₁,S₁,if_true] using h
      · rw [vu (n+1) he,su (n+1) he,show P₁ n=p n from if_neg he.ne]
        exact prev n he
  obtain ⟨v,p,s,hv,hs,h⟩ := partialSolution N le_rfl
  refine ⟨v,p,s,hc,hl,zero,inc,hv,hs,skew,?_,?_,fun n hn => (h n hn).2⟩
  · intro n hn
    simpa only [if_pos hn,convectionLoad] using (h n (hn.trans_le hl)).1
  · intro n hn hn'
    simpa only [if_neg (not_lt.mpr hn)] using (h n hn').1

/-- All computed predictor and endpoint values agree for any two
solutions of the same finite-dimensional equations. -/
theorem WeightedTrajectory.unique [FiniteDimensional ℝ V]
    (sol : WeightedTrajectory N cut t ν γ u₀ J B U P S)
    (other : WeightedTrajectory N cut t ν γ u₀ J B U' P' S')
    (hν : 0 ≤ ν) (hγ : 0 ≤ γ) :
    (∀ n ≤ N, U n=U' n ∧ S n=S' n) ∧ ∀ n < N, P n=P' n := by
  have update {v p : ℕ → V} {s : ℕ → ℝ}
      (h : WeightedTrajectory N cut t ν γ u₀ J B v p s) {n : ℕ} (hn : n < N) :
      Update J B t cut n ν γ (v n) (history t v n) (s n) (p n,v (n+1),s (n+1)) := by
    refine ⟨?_,h.advance n hn⟩
    split
    · exact h.oseen n (by assumption)
    · exact h.extrapolate n (by omega) hn
  have step (n : ℕ) (hn : n < N) (past : ∀ i ≤ n, U i=U' i ∧ S i=S' i) :
      (P n,U (n+1),S (n+1))=(P' n,U' (n+1),S' (n+1)) := by
    have h := update sol hn
    rw [(past n le_rfl).1,(past n le_rfl).2,
      past_history n t U U' (fun i hi => (past i hi).1)] at h
    exact (unique_update J B sol.skew cut hν hγ (sol.time_nonneg hn.le)
      (sol.inc n hn) (U' n) (history t U' n) (S' n)).unique h (update other hn)
  have endpoints (n : ℕ) (hn : n ≤ N) : U n=U' n ∧ S n=S' n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => exact ⟨sol.initial.trans other.initial.symm,
                        sol.scalarInitial.trans other.scalarInitial.symm⟩
      | succ n =>
        have h := step n hn (fun i hi => ih i (by omega) (by omega))
        exact Prod.mk.inj (Prod.mk.inj h).2
  exact ⟨endpoints,fun n hn =>
    (Prod.mk.inj (step n hn (fun i hi => endpoints i (hi.trans hn.le)))).1⟩

/-- The full dissipation, including the two jump terms at their respective
weights. It coincides with the observable D in the unforced Julia solver. -/
noncomputable def spentEnergy (J : H ≃L[ℝ] V) (ν γ : ℝ) (cut : ℕ)
    (t : ℕ → ℝ) (U : ℕ → V) (S : ℕ → ℝ) (n : ℕ) : ℝ :=
  let θ := velocityWeight cut t n
  let ϑ := savWeight n
  (2*θ-1)*‖U (n+1)-U n‖^2+(2*ϑ-1)*(S (n+1)-S n)^2+
    2*(t (n+1)-t n)*(ν*‖J.symm (stage θ (U (n+1)) (U n))‖^2+
      γ*(scalarStage ϑ (S (n+1)) (S n))^2)

/-- The exact cumulative joint energy identity from the projected datum. -/
theorem WeightedTrajectory.energy_sum (sol : WeightedTrajectory N cut t ν γ u₀ J B U P S)
    {m : ℕ} (hm : m ≤ N) :
    ‖U m‖^2+(S m)^2+∑ n ∈ Finset.range m, spentEnergy J ν γ cut t U S n=‖u₀‖^2+1 := by
  induction m with
  | zero => simp [sol.initial,sol.scalarInitial]
  | succ m ih =>
    have hs := (sol.advance m hm).energy
    dsimp only [ContinuousLinearMap.coe_coe] at hs
    rw [stokesOperator_energy] at hs
    rw [Finset.sum_range_succ]
    unfold spentEnergy
    dsimp only
    have hp := ih (by omega)
    unfold spentEnergy at hp
    dsimp only at hp
    linarith only [hs,hp]

end CNSAV
