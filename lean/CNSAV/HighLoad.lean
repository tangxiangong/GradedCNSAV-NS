import CNSAV.Comparison

/-! Fractional estimates for the actual force. Before the switch the
Oseen identity removes the predictor without division by a scalar. After
the switch the two historical velocities carry the clipped weight. -/

namespace CNSAV.Paper
open scoped RealInnerProductSpace BigOperators
open DiscreteInitial

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {N n i j cut : ℕ} {t : ℕ → ℝ} {τ α K R C p γ a b ρ δ ε : ℝ}
    {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {Z : Seminorm ℝ V}
    {L D : V →ₗ[ℝ] V} {u₀ z : V} {u : ℝ → V} {U P : ℕ → V} {S : ℕ → ℝ}

/-- Uniform multiplier before squaring in the force estimate. -/
noncomputable def forceFactor (g : Grid N t τ α) (K R : ℝ) :=
  K*(1+savLimit R)*historyFactor g

/-- Squared force constant including the change of time weights. -/
noncomputable def forceCost (g : Grid N t τ α) (K R p : ℝ) :=
  2*(forceFactor g K R)^2*g.nodeRatio^p

/-- Positive uniform bound on the affine coefficients. -/
theorem Grid.history_one (g : Grid N t τ α) : 1 ≤ historyFactor g := by
  unfold historyFactor
  linarith [g.stepRatio_pos]

omit [CompleteSpace V] in
/-- Nonnegativity of each nodal high norm for an increasing grid. -/
theorem high_nonneg (L : V →ₗ[ℝ] V) (U : ℕ → V) (cut : ℕ) (p : ℝ)
    (h : 0 ≤ clipped cut t i) : 0 ≤ highEnergy L p cut t U i := by
  unfold highEnergy
  positivity

/-- Conversion of a two-term product estimate to weighted squares. -/
theorem force_weight {x y d c w A F z X Y : ℝ}
    (hd : 0 ≤ d) (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ c) (hp : 0 ≤ p)
    (hx' : d ≤ c*x) (hy' : d ≤ c*y) (hf : 0 ≤ F)
    (h : F ≤ A*z*(X+Y)) (hw : w=x^p*X^2+y^p*Y^2) :
    d^p*F^2 ≤ 2*A^2*c^p*z^2*w := by
  have h₁ := Real.rpow_le_rpow hd hx' hp
  have h₂ := Real.rpow_le_rpow hd hy' hp
  rw [Real.mul_rpow hc hx] at h₁
  rw [Real.mul_rpow hc hy] at h₂
  have h₃ : d^p*(X+Y)^2 ≤ 2*c^p*w := by
    rw [hw]
    linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg X),
      mul_le_mul_of_nonneg_right h₂ (sq_nonneg Y),
      mul_nonneg (Real.rpow_nonneg hd p) (sq_nonneg (X-Y))]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hf h 2) (Real.rpow_nonneg hd p)).trans
  linarith only [mul_le_mul_of_nonneg_left h₃ (sq_nonneg (A*z))]

omit [CompleteSpace V] in
/-- A stage of two vectors, measured after a linear map. -/
theorem stage_linear {θ : ℝ} (v w : V) (L : V →ₗ[ℝ] V) (hθ : 1/2 ≤ θ ∧ θ ≤ 1) :
    ‖L (stage θ v w)‖ ≤ ‖L v‖+‖L w‖ := by
  rw [stage,map_add,map_smul,map_smul]
  exact stage_bound hθ (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_left (norm_nonneg _))

variable (sol : WeightedTrajectory (N+2) cut t 1 γ u₀ J B U P S)
    (init : ‖u₀‖^2 ≤ R) (hγ : 0 ≤ γ) (hT : γ*t (N+2) ≤ 1) (g : Grid N t τ α)
    (sp : Fractional J B Z L D p K)
include sol init hγ hT sp

/-- The predicted load costs only the new and immediately preceding
fractional energies, which is important in the small-time induction. -/
theorem predicted_force [FiniteDimensional ℝ V] (lo : 2 ≤ n) (hn : n < cut) :
    let M := highEnergy L p cut t U
    (clipped cut t (n+1))^p*‖D (velocityForce B γ t S U P n)‖^2 ≤
      forceCost g K R p*(Z (history t U n))^2*(M (n+1)+M n) := by
  have hi := hn.trans_le sol.last
  have ht := sol.time_nonneg hi.le
  have hc := shift_positive cut ht (sol.inc n hi)
  have hd := ht.trans (sol.inc n hi).le
  have hφ := zero_lt_one.trans_le g.nodeRatio_pos
  have ratio : t (n+1) ≤ g.nodeRatio*t n := by
    obtain ⟨j,rfl⟩ : ∃ j, n=j+2 := ⟨n-2,by omega⟩
    exact (g.adjacentNodes j (by omega)).1
  simp only [highEnergy,clipped,min_eq_left (show n+1 ≤ cut from hn),min_eq_left hn.le]
  apply force_weight hd hd ht hφ.le (zero_lt_one.trans sp.lower).le
    (le_mul_of_one_le_left hd g.nodeRatio_pos) ratio (norm_nonneg _) _ rfl
  obtain ⟨v,hv,he⟩ := predicted_load sol hn
  let Y := history t U n
  let W := stageValue cut t U (n+1)
  have hK := zero_le_one.trans sp.one
  have hZ : 0 ≤ Z Y := apply_nonneg _ _
  have hS := (multiplier sol init hγ hT hi).2
  have hS' := (abs_nonneg _).trans hS
  have hw : ‖L W‖ ≤ ‖L (U (n+1))‖+‖L (U n)‖ :=
    stage_linear _ _ _ (weights_bounds cut ht (sol.inc n hi)).1
  have h₁ := (sp.product Y W).trans (mul_le_mul_of_nonneg_left hw (by positivity))
  have h₂ := (sp.product Y v).trans (mul_le_mul_of_nonneg_left
    (sp.toPowerScale.contract hc.le hv) (by positivity))
  have h₃ := (mul_le_mul hS h₂ (norm_nonneg _) hS').trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (norm_nonneg (L (U (n+1))))) (by positivity)) hS')
  rw [velocityForce,neg_smul,map_neg,norm_neg]
  rw [show beta γ t n*scalarStage (savWeight n) (S (n+1)) (S n)=
    1+SAV.deviation γ t S n by unfold SAV.deviation; ring,he,map_add,map_smul]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs]
  apply (add_le_add h₁ h₃).trans
  have hh : K*(1+savLimit R) ≤ forceFactor g K R :=
    le_mul_of_one_le_right (by positivity) g.history_one
  exact le_trans (le_of_eq (by dsimp [Y]; ring))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh hZ)
      (add_nonneg (norm_nonneg _) (norm_nonneg _)))

/-- The ordinary CN force involves just the two old fractional energies.
At the first such step the older time can still be smaller than the cut. -/
theorem extrapolated_force (hn : cut ≤ n) (hi : n < N+2) :
    let M := highEnergy L p cut t U
    (clipped cut t (n+1))^p*‖D (velocityForce B γ t S U P n)‖^2 ≤
      forceCost g K R p*(Z (history t U n))^2*(M n+M (n-1)) := by
  have lo := sol.starts.trans hn
  have hc := sol.time_nonneg sol.last
  have ho := sol.time_nonneg (show min (n-1) cut ≤ N+2 by omega)
  have ratio : t cut ≤ g.nodeRatio*t (min (n-1) cut) := by
    rcases le_total (n-1) cut with ha|ha
    · rw [min_eq_left ha]
      exact (nodes_mono sol.inc (show cut ≤ n+1 by omega) hi).trans
        (g.patch_geometry sol.origin sol.inc lo hi).2.2.1
    · rw [min_eq_right ha]
      exact le_mul_of_one_le_left hc g.nodeRatio_pos
  simp only [highEnergy,clipped,min_eq_right (show cut ≤ n+1 by omega),min_eq_right hn]
  apply force_weight hc hc ho (zero_le_one.trans g.nodeRatio_pos) (zero_lt_one.trans sp.lower).le
    (le_mul_of_one_le_left hc g.nodeRatio_pos) ratio (norm_nonneg _) _ rfl
  let Y := history t U n
  have hK := zero_le_one.trans sp.one
  have hZ : 0 ≤ Z Y := apply_nonneg _ _
  have hS := (multiplier sol init hγ hT hi).1
  have hS' := (abs_nonneg _).trans hS
  have hF := zero_le_one.trans g.history_one
  have hy : ‖L Y‖ ≤ historyFactor g*(‖L (U n)‖+‖L (U (n-1))‖) :=
    g.history_le sol.origin sol.inc lo hi ((normSeminorm ℝ V).comp L) U
  rw [velocityForce,map_smul,norm_smul,Real.norm_eq_abs,abs_neg,convectionLoad,
    sol.extrapolate n hn hi]
  have h₁ := (sp.product Y Y).trans (mul_le_mul_of_nonneg_left hy (by positivity))
  exact (mul_le_mul (hS.trans (le_add_of_nonneg_left zero_le_one)) h₁ (norm_nonneg _)
    (by positivity)).trans_eq (by unfold forceFactor Y; ring)

end CNSAV.Paper
