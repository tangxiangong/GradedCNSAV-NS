import CNSAV.Separated

/-! The startup and order-p inputs of the continuation theorem. All
quantities in the bounds are determined before starting the induction. -/

namespace CNSAV.Paper
open scoped RealInnerProductSpace BigOperators
open DiscreteInitial

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {N n i j cut : ℕ} {t : ℕ → ℝ} {τ α K R C p γ a b ρ δ ε : ℝ}
    {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {Z : Seminorm ℝ V}
    {L D : V →ₗ[ℝ] V} {u₀ z : V} {u : ℝ → V} {U P : ℕ → V} {S : ℕ → ℝ}
open LocalLoad

/-- Coefficient for all four estimates at nodes one and two. -/
noncomputable def startCap (g : Grid N t τ α) (K R p δ : ℝ) :=
  let X := Real.sqrt (strongCost K R p*δ^(1/p))
  let A := Flow.pointCap 2 K R
  max (max (2*(R+1)) (X+A))
    (max (2*(A+K*A^2)) ((R+1)*(X+Real.sqrt (1+g.grade^2)*(K*(R+1)))))

/-- The Poincaré constant of the conforming space acts by duality
on any projected force. -/
theorem dual_poincare (h : ∀ v, ‖v‖ ≤ K*‖J.symm v‖) (hK : 0 ≤ K) (v : V) :
    negativeNorm J v ≤ K*‖v‖ := by
  apply negativeNorm_le_of_pairing J v (by positivity)
  intro x
  exact (abs_real_inner_le_norm v x).trans
    ((mul_le_mul_of_nonneg_left (h x) (norm_nonneg _)).trans_eq (by ring))

variable {g : Grid N t τ α} (sol : WeightedTrajectory (N+2) cut t 1 γ u₀ J B U P S)
    (init : ‖u₀‖^2 ≤ R) (hγ : 0 ≤ γ) (f : Flow J B u₀ u)
    (sp : Fractional J B Z L D p K)
include sol init hγ f sp

/-- Every estimate needed by the two-step startup comparison. In
particular the velocity at time zero is used only in the mass norm. -/
theorem startup_inputs (e : Early g L Z U j cut p δ ε)
    (hC : startCap g K R p δ ≤ C) :
    Startup.Inputs J B t u₀ U (u ∘ t) C := by
  let X := Real.sqrt (strongCost K R p*δ^(1/p))
  let A := Flow.pointCap 2 K R
  have hc : (2*(R+1) ≤ C ∧ X+A ≤ C) ∧
      2*(A+K*A^2) ≤ C ∧ (R+1)*(X+Real.sqrt (1+g.grade^2)*(K*(R+1))) ≤ C := by
    simpa only [startCap,max_le_iff] using hC
  obtain ⟨⟨hm,hg⟩,hd,hv⟩ := hc
  have hR := (sq_nonneg _).trans init
  have hK := zero_le_one.trans sp.one
  have hu : ‖u₀‖ ≤ R+1 := by nlinarith only [init,hR,sq_nonneg (‖u₀‖-1)]
  have ht (n : ℕ) (hn : n < 2) := (sol.time_nonneg (by omega : n ≤ N+2)).trans_lt
    (sol.inc n (by omega))
  have hx (n : ℕ) (hn : n < 2) : Real.sqrt (t (n+1))*Z (U (n+1)) ≤ X :=
    e.strong sol init hγ sp (by omega) (hn.trans_le e.starts)
  constructor
  · intro n hn
    exact (add_le_add (joint_mass sol init hγ (by omega : n+1 ≤ N+2)).1
      ((f.mass (ht n hn).le).trans hu)).trans (by rwa [← two_mul])
  · intro n hn
    rw [mul_add]
    exact (add_le_add ((mul_le_mul_of_nonneg_left (sp.grad _)
        (Real.sqrt_nonneg _)).trans (hx n hn))
      (sp.toVelocityEstimates.reference f init (ht n hn)).1.grad).trans hg
  · intro n hn
    exact (sp.toVelocityEstimates.initial_increment f init (ht n hn).le).trans
      (mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg _))
  · intro n hn x he
    have h := (joint_mass sol init hγ (by omega : n ≤ N+2)).1
    have hs := sub_pos.mpr (sol.inc n (by omega))
    have hw := sp.toVelocityEstimates.scaled hs.le (shift_estimates hs he).1
    have hy := hw.trans (mul_le_mul_of_nonneg_left h hK)
    have ha : Real.sqrt (t (n+1))*Z x ≤ Real.sqrt (1+g.grade^2)*(K*(R+1)) := by
      have hr := Real.sqrt_le_sqrt (g.start_scale sol.origin sol.inc hn)
      rw [Real.sqrt_mul (by positivity)] at hr
      exact (mul_le_mul_of_nonneg_right hr (apply_nonneg _ _)).trans
        ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left hy (Real.sqrt_nonneg _)))
    apply le_trans _ hv
    apply (mul_le_mul_of_nonneg_left (add_le_add (sp.right _ _) (sp.right _ _))
      (Real.sqrt_nonneg _)).trans
    have h₁ := mul_le_mul h (add_le_add (hx n hn) ha) (by positivity) (by positivity)
    linarith only [h₁]

/-- The regularity test on either side of the switch. Its coefficient
depends on old velocities alone through the continuation hypothesis. -/
theorem regular_product [FiniteDimensional ℝ V] (g : Grid N t τ α)
    (hT : γ*t (N+2) ≤ 1) (ha : 0 < a) (hj : 2 ≤ j) (sep : a ≤ t (j-1))
    (lo : j ≤ n) (hi : n < N+2)
    (prev : Ready j (fun i => Z (err U (u ∘ t) i)) (n+1)) :
    let M := highEnergy L p cut t U
    (clipped cut t (n+1))^p*‖D (velocityForce B γ t S U P n)‖^2 ≤
      lateProduct g K R p a*(M (n+1)+M n+M (n-1)) := by
  intro M
  have hy := (late_bounds sol init f g sp.toVelocityEstimates ha hj sep lo hi prev).1
  have hc := (g.local_constants sp.one ((sq_nonneg _).trans init) (p := p)).2.2.2.2
  have he (i : ℕ) (hi : i ≤ N+2) : 0 ≤ M i :=
    high_nonneg _ _ _ _ (sol.time_nonneg (by omega : min i cut ≤ N+2))
  have h₁ := he (n+1) hi
  have h₂ := he n hi.le
  have h₃ := he (n-1) (by omega)
  have h : forceCost g K R p*(Z (history t U n))^2 ≤ lateProduct g K R p a :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (apply_nonneg _ _) hy 2) hc
  have hp : 0 ≤ lateProduct g K R p a := mul_nonneg hc (sq_nonneg _)
  rcases lt_or_ge n cut with hn|hn
  · exact (predicted_force sol init hγ hT g sp (hj.trans lo) hn).trans
      (mul_le_mul h (le_add_of_nonneg_right h₃) (add_nonneg h₁ h₂) hp)
  · exact (extrapolated_force sol init hγ hT g sp hn hi).trans
      (mul_le_mul h (add_le_add (le_add_of_nonneg_left h₁) le_rfl) (add_nonneg h₂ h₃) hp)

end CNSAV.Paper
