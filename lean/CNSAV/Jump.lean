import CNSAV.SmallTrajectory

/-! Passing from the predicted-stage gradient to the nodal gradient
without a mesh restriction. The local high test pays for the fractional
term and the exact velocity jump pays for the mass term. -/

namespace CNSAV.Paper
open scoped RealInnerProductSpace BigOperators
open DiscreteInitial

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {N n i j cut : ℕ} {t : ℕ → ℝ} {τ α K R C p γ a b ρ δ ε : ℝ}
    {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {Z : Seminorm ℝ V}
    {L D : V →ₗ[ℝ] V} {u₀ z : V} {u : ℝ → V} {U P : ℕ → V} {S : ℕ → ℝ}

/-- Bound the first spatial order by mass and order p with parabolic
weights. The constant is independent of the time scale. -/
theorem Fractional.first (sp : Fractional J B Z L D p K) {s : ℝ} (hs : 0 ≤ s) (x : V) :
    s*‖J.symm x‖^2 ≤ K^2*(‖x‖^2+s^p*‖L x‖^2) := by
  obtain ⟨he,he'⟩ := sp.toPowerScale.exponent
  have h := sp.strong_weight (R := ‖x‖-1) hs (x := x) (by ring_nf; exact le_rfl) le_rfl
  rw [strongCost,sub_add_cancel,mul_pow,← Real.rpow_mul_natCast (norm_nonneg x),
    mul_comm (1-1/p),Real.rpow_natCast_mul (norm_nonneg x),mul_assoc] at h
  have hp : 0 ≤ s^p*‖L x‖^2 := by positivity
  have hh := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr he'.le) he.le
    (sq_nonneg ‖x‖) hp (sub_add_cancel 1 (1/p))
  have h₁ := mul_le_of_le_one_left (sq_nonneg ‖x‖) (by linarith : 1-1/p ≤ 1)
  have h₂ := mul_le_of_le_one_left hp he'.le
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (sp.grad x) 2) hs).trans
    (h.trans (mul_le_mul_of_nonneg_left (hh.trans (add_le_add h₁ h₂)) (sq_nonneg _)))

omit [CompleteSpace H] [CompleteSpace V] in
/-- Twice the stage and jump squares dominate the new endpoint square. -/
theorem stage_jump (J : H ≃L[ℝ] V) {θ : ℝ} (hθ : 1/2 ≤ θ ∧ θ ≤ 1) (x y : V) :
    ‖J.symm x‖^2 ≤ 2*‖J.symm (stage θ x y)‖^2+2*‖J.symm (x-y)‖^2 := by
  have h : stage θ x y+(1-θ) • (x-y)=x := by unfold stage; module
  have hn : ‖J.symm x‖ ≤ ‖J.symm (stage θ x y)‖+‖J.symm (x-y)‖ := by
    have h₁ := norm_add_le (J.symm (stage θ x y)) (J.symm ((1-θ) • (x-y)))
    rw [← map_add,h,map_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hθ.2)] at h₁
    exact h₁.trans (add_le_add le_rfl
      (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hθ.1])))
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hn 2,
    sq_nonneg (‖J.symm (stage θ x y)‖-‖J.symm (x-y)‖)]

/-- Each retained jump on the regular predicted part dominates half
the local ratio times the mass square. -/
theorem jump_spent (sol : WeightedTrajectory (N+2) cut t 1 γ u₀ J B U P S)
    (hγ : 0 ≤ γ) (lo : 2 ≤ n) (hi : n < cut) :
    relStep t n*‖U (n+1)-U n‖^2 ≤ 2*spentEnergy J 1 γ cut t U S n := by
  have hn := hi.trans_le sol.last
  have hs := sol.time_nonneg hn.le
  have ht := sol.inc n hn
  have h := hs.trans_lt ht
  have hθ : relStep t n ≤ 2*(2*velocityWeight cut t n-1) := by
    rw [relStep,velocityWeight,if_pos hi,weightedTheta_jump_regular lo hs ht,← mul_div_assoc]
    rw [div_le_div_iff₀ h (by positivity)]
    nlinarith only [sq_nonneg (t (n+1)-t n)]
  have hk := sub_nonneg.mpr ht.le
  have hh := (weights_bounds cut hs ht).2.1
  have hd := mul_nonneg hk (mul_nonneg hγ (sq_nonneg (scalarStage (savWeight n) (S (n+1)) (S n))))
  unfold spentEnergy
  dsimp only
  linarith only [mul_le_mul_of_nonneg_right hθ (sq_nonneg ‖U (n+1)-U n‖),
    mul_nonneg (by linarith : 0 ≤ 2*savWeight n-1) (sq_nonneg (S (n+1)-S n)),
    mul_nonneg hk (sq_nonneg ‖J.symm (stage (velocityWeight cut t n) (U (n+1)) (U n))‖),hd]

/-- Pointwise time-weighted first derivative of a jump in terms of the
two high energies at the ends of the step. -/
theorem fractional_jump (sol : WeightedTrajectory (N+2) cut t 1 γ u₀ J B U P S)
    (g : Grid N t τ α) (sp : Fractional J B Z L D p K) (lo : 2 ≤ n) (hi : n < cut) :
    let M := highEnergy L p cut t U
    t (n+1)*‖J.symm (U (n+1)-U n)‖^2 ≤
      K^2*(‖U (n+1)-U n‖^2+2*g.nodeRatio^p*(M (n+1)+M n)) := by
  have hn := hi.trans_le sol.last
  have hs := sol.time_nonneg hn.le
  have ht := sol.time_nonneg hn
  have hr := zero_le_one.trans g.nodeRatio_pos
  have hp := (zero_lt_one.trans sp.lower).le
  have hc : t (n+1) ≤ g.nodeRatio*t n := by
    obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
    exact (g.adjacentNodes k (by omega)).1
  intro M
  apply (sp.first ht _).trans
  apply mul_le_mul_of_nonneg_left (add_le_add le_rfl _) (sq_nonneg _)
  unfold M highEnergy clipped
  rw [min_eq_left hi,min_eq_left hi.le,map_sub]
  apply force_weight ht ht hs hr hp (le_mul_of_one_le_left ht g.nodeRatio_pos)
    hc (norm_nonneg _) (A := 1) (z := 1) (X := ‖L (U (n+1))‖) (Y := ‖L (U n)‖) _ rfl |>.trans_eq
  · ring
  · simpa only [one_mul] using norm_sub_le (L (U (n+1))) (L (U n))

/-- Coefficient on a retained nodal term after the jump decomposition. -/
noncomputable def jumpCost (g : Grid N t τ α) (K p : ℝ) :=
  8*K^2*g.nodeRatio^p/localGain g

/-- A stepwise nodal gradient bound. For the two Euler steps no
fractional term is needed, since the stage equals the right endpoint. -/
theorem nodal_test (sol : WeightedTrajectory (N+2) cut t 1 γ u₀ J B U P S)
    (hγ : 0 ≤ γ) (g : Grid N t τ α) (sp : Fractional J B Z L D p K) (hi : n < cut) :
    let M := highEnergy L p cut t U
    k t (n+1)*‖J.symm (U (n+1))‖^2 ≤
      (1+4*K^2)*spentEnergy J 1 γ cut t U S n+
        jumpCost g K p*(if n < 2 then 0 else nodalCost g M n) := by
  intro M
  have hn := hi.trans_le sol.last
  have hs := sol.time_nonneg hn.le
  have ht := sol.inc n hn
  have hb := hs.trans_lt ht
  have hk := sub_nonneg.mpr ht.le
  have hu := stage_cost_le sol hγ hn
  have hu' : 0 ≤ stageCost J cut t U n := mul_nonneg hk (sq_nonneg _)
  have hv := mul_nonneg (sq_nonneg K) ((mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hu').trans hu)
  rw [k,Nat.add_sub_cancel]
  by_cases lo : n < 2
  · simp only [stageCost,stageValue,Nat.add_sub_cancel,velocityWeight,if_pos hi,weightedTheta,
      if_pos lo,stage,one_smul,sub_self,zero_smul,add_zero] at hu hu'
    rw [if_pos lo]
    linarith only [hu,hu',hv]
  rw [if_neg lo]
  have hl := le_of_not_gt lo
  have h₁ := mul_le_mul_of_nonneg_left
    (stage_jump J (weights_bounds cut hs ht).1 (U (n+1)) (U n)) hk
  have h₂ := mul_le_mul_of_nonneg_left (fractional_jump sol g sp hl hi)
    (div_nonneg hk hb.le)
  rw [← mul_assoc,div_mul_cancel₀ _ hb.ne'] at h₂
  have h₃ := mul_le_mul_of_nonneg_left (jump_spent sol hγ hl hi) (sq_nonneg K)
  have hg : 0 < localGain g := by
    have hr := zero_lt_one.trans_le g.nodeRatio_pos
    unfold localGain
    positivity
  have eq : jumpCost g K p*nodalCost g M n=
      4*K^2*g.nodeRatio^p*relStep t n*(M (n+1)+M n) := by
    unfold jumpCost nodalCost
    field_simp
    ring
  rw [eq]
  change _ ≤ _+4*K^2*g.nodeRatio^p*relStep t n*(M (n+1)+M n)
  simp only [stageCost,stageValue,Nat.add_sub_cancel] at hu
  unfold M relStep at *
  linarith only [h₁,h₂,h₃,hu]

end CNSAV.Paper
