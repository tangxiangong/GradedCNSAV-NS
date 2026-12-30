import CNSAV.HighLoad

/-! The small-time high norm test on the computed, predicted segment.
Only values at strictly earlier nodes enter the extrapolated coefficient. -/

namespace CNSAV.Paper
open scoped RealInnerProductSpace BigOperators
open DiscreteInitial

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {N n i j cut : ℕ} {t : ℕ → ℝ} {τ α K R C p γ a b ρ δ ε : ℝ}
    {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {Z : Seminorm ℝ V}
    {L D : V →ₗ[ℝ] V} {u₀ z : V} {u : ℝ → V} {U P : ℕ → V} {S : ℕ → ℝ}

/-- Coefficient of the positive nodal term in the local test. -/
noncomputable def localGain (g : Grid N t τ α) := (1/g.nodeRatio)^2/4

/-- One constant covers both the stage and force in the local test. -/
noncomputable def localCost (g : Grid N t τ α) (K R p : ℝ) :=
  max (stageCoeff p K (1/g.nodeRatio)) (forceCost g K R p)

/-- The coefficient for the weighted embedding of a mass-bounded endpoint. -/
noncomputable def strongCost (K R p : ℝ) := (K*(R+1)^(1-1/p))^2

/-- Coefficient for the weighted, extrapolated strong norm. -/
noncomputable def oldCost (g : Grid N t τ α) (K R p : ℝ) :=
  4*(historyFactor g)^2*g.nodeRatio*strongCost K R p

/-- Squared high energy threshold at an early node. -/
noncomputable def localLimit (g : Grid N t τ α) (K R p ε : ℝ) :=
  localTolerance p (oldCost g K R p) (localCost g K R p) (localGain g) ε

/-- Squared weighted strong norm of the known extrapolation. -/
noncomputable def oldSize (Z : Seminorm ℝ V) (t : ℕ → ℝ) (U : ℕ → V) (i : ℕ) :=
  t i*(Z (history t U (i-1)))^2

/-- Positivity of the common coefficients in the local induction. -/
theorem Grid.local_constants (g : Grid N t τ α) (hK : 1 ≤ K) (hR : 0 ≤ R) :
    0 < oldCost g K R p ∧ 0 < localCost g K R p ∧ 0 < localGain g ∧
    1 ≤ stageCoeff p K (1/g.nodeRatio) ∧ 0 ≤ forceCost g K R p := by
  have h := zero_lt_one.trans_le g.history_one
  have h' := zero_lt_one.trans_le g.nodeRatio_pos
  have ht : 1 ≤ stageCoeff p K (1/g.nodeRatio) := by
    unfold stageCoeff youngCoeff
    exact le_add_of_nonneg_right (by positivity)
  refine ⟨?_,(zero_lt_one.trans_le ht).trans_le (le_max_left _ _),?_,ht,?_⟩
  · unfold oldCost strongCost
    positivity
  · unfold localGain
    positivity
  · unfold forceCost
    positivity

/-- Weighted form of the discrete strong embedding. The fractional
weight cancels before the endpoint mass is estimated. -/
theorem Fractional.strong_weight (sp : Fractional J B Z L D p K)
    {s : ℝ} {x : V} (hs : 0 ≤ s) (hx : ‖x‖ ≤ R+1) (hm : s^p*‖L x‖^2 ≤ δ) :
    s*(Z x)^2 ≤ strongCost K R p*δ^(1/p) := by
  have hk := zero_le_one.trans sp.one
  have hp := zero_lt_one.trans sp.lower
  obtain ⟨he,he'⟩ := sp.toPowerScale.exponent
  have h₁ := (sp.embedding x).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hx
      (sub_nonneg.mpr he'.le)) hk) (by positivity))
  have h₂ := Real.rpow_le_rpow (by positivity) hm he.le
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul hs,
    mul_one_div_cancel hp.ne',Real.rpow_one,← Real.rpow_natCast_mul (norm_nonneg _),
    mul_comm ((2:ℕ):ℝ),Real.rpow_mul_natCast (norm_nonneg _)] at h₂
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (apply_nonneg _ _) h₁ 2) hs).trans
  rw [mul_pow,mul_left_comm]
  exact mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)

variable (sol : WeightedTrajectory (N+2) cut t 1 γ u₀ J B U P S)
    (init : ‖u₀‖^2 ≤ R) (hγ : 0 ≤ γ) (hT : γ*t (N+2) ≤ 1) (g : Grid N t τ α)
    (sp : Fractional J B Z L D p K)
include sol init hγ sp

/-- The history estimate includes step two, whose advecting velocity
is exactly the first computed endpoint. -/
theorem local_history (hN : 0 < N) (lo : 1 ≤ n) (hi : n < cut)
    (prev : ∀ l, 1 ≤ l → l ≤ n → highEnergy L p cut t U l ≤ δ) :
    oldSize Z t U (n+1) ≤ oldCost g K R p*δ^(1/p) := by
  have hn := hi.trans_le sol.last
  have hr := zero_le_one.trans g.nodeRatio_pos
  have hf := g.history_one
  have ht := sol.time_nonneg hn
  have node (l : ℕ) (hl : 1 ≤ l) (hl₁ : l ≤ n) (hl₂ : n-1 ≤ l) :
      t (n+1)*(Z (U l))^2 ≤ g.nodeRatio*(strongCost K R p*δ^(1/p)) := by
    have htime : t (n+1) ≤ g.nodeRatio*t l := by
      by_cases h : n=1
      · subst n
        have e : l=1 := by omega
        subst l
        exact (sol.inc 2 (by omega)).le.trans (g.adjacentNodes 0 hN).2
      exact (g.patch_geometry sol.origin sol.inc (by omega) hn).2.2.1.trans
        (mul_le_mul_of_nonneg_left (nodes_mono sol.inc hl₂ (by omega)) hr)
    have hm := prev l hl hl₁
    rw [highEnergy,clipped,min_eq_left (by omega : l ≤ cut)] at hm
    have hd := sp.strong_weight (sol.time_nonneg (by omega : l ≤ N+2))
      (joint_mass sol init hγ (by omega : l ≤ N+2)).1 hm
    apply (mul_le_mul_of_nonneg_right htime (sq_nonneg _)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hd hr
  have hx := node n lo le_rfl (by omega)
  unfold oldSize oldCost
  rw [Nat.add_sub_cancel]
  by_cases h : n=1
  · rw [history,if_pos (by omega : n < 2)]
    have hp := (mul_nonneg ht (sq_nonneg _)).trans hx
    exact hx.trans ((le_mul_of_one_le_left hp
      (by nlinarith : 1 ≤ 4*(historyFactor g)^2)).trans_eq (by ring))
  have hy := node (n-1) (by omega) (by omega) le_rfl
  have hs := pow_le_pow_left₀ (apply_nonneg _ _) (g.history_le sol.origin sol.inc
    (by omega : 2 ≤ n) hn Z U) 2
  rw [mul_pow] at hs
  have h₁ := mul_le_mul_of_nonneg_left hs ht
  have h₂ := mul_nonneg ht (sq_nonneg (Z (U n)-Z (U (n-1))))
  linarith only [h₁,mul_le_mul_of_nonneg_left (add_le_add hx hy) (sq_nonneg (historyFactor g)),
    mul_nonneg (sq_nonneg (historyFactor g)) h₂]

include hT

/-- One local high test, in the precise normalization of
DiscreteInitial.uniform_local_bounds. -/
theorem local_test [FiniteDimensional ℝ V] (lo : 2 ≤ n) (hi : n < cut) :
    let M := highEnergy L p cut t U
    let C := localCost g K R p
    M (n+1)-M n+localGain g*relStep t n*(M (n+1)+M n) ≤
      C*stageCost J cut t U n+C*oldSize Z t U (n+1)*relStep t n*(M (n+1)+M n) := by
  intro M C
  have hn := hi.trans_le sol.last
  have ht := sol.inc n hn
  have hk := sub_pos.mpr ht
  have hb := (sol.time_nonneg hn.le).trans_lt ht
  have hd : 0 < clipped cut t (n+1) := by rwa [clipped,min_eq_left hi]
  have hq := one_div_pos.mpr (zero_lt_one.trans_le g.nodeRatio_pos)
  let W := stageValue cut t U (n+1)
  have hD : 0 ≤ ⟪L (stokesOperator J W),L W⟫ := by
    rw [sp.toPowerScale.stiffness]; positivity
  have h := velocity_high_step sol L lo hn sp.lower.le sp.upper.le hq
    (clipped_ratio g sol.origin sol.inc sol.starts lo hn)
    hD (sp.toPowerScale.high_test W hd hq)
    (sp.toPowerScale.test (velocityForce B γ t S U P n) W)
  have hh : nodeGain (1/g.nodeRatio) cut t n=localGain g*relStep t n := by
    rw [nodeGain,clipped,clipped,min_eq_left hi,min_eq_left hi.le,localGain,relStep]
    ring
  rw [hh] at h
  apply le_trans (le_add_of_nonneg_right (mul_nonneg (mul_nonneg
    (mul_nonneg (by positivity) hk.le) (Real.rpow_nonneg hd.le p)) hD)) h |>.trans
  apply add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (show 0 ≤ stageCost J cut t U n from mul_nonneg hk.le (sq_nonneg _)))
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left (predicted_force sol init hγ hT g sp lo hi) hk.le).trans
  have hm : 0 ≤ M (n+1)+M n := add_nonneg (high_nonneg _ _ _ _ hd.le)
    (high_nonneg _ _ _ _ (sol.time_nonneg (by omega : min n cut ≤ N+2)))
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right (stageCoeff p K (1/g.nodeRatio)) _)
      (sq_nonneg _)) hm) hk.le)
  unfold oldSize relStep C localCost
  rw [Nat.add_sub_cancel]
  exact le_of_eq (by field_simp)

end CNSAV.Paper
