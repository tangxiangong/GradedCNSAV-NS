import CNSAV.GradientRate

/-! Local second-order bounds for the velocity, velocity gradient and
exponential SAV, and the velocity comparison with the PDE solution. -/
namespace CNSAV.Paper

variable {H V W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable {N cut j : ℕ} {t : ℕ → ℝ} {τ α γ : ℝ} {u₀ : V}
    {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {U P ref M F : ℕ → V}
    {S : ℕ → ℝ} {g : Grid N t τ α} {c : Controls}
    (sol : WeightedTrajectory (N+2) cut t 1 γ u₀ J B U P S)
    (data : AnalyticInputs J B g c cut j u₀ U ref M F P S γ)

variable [FiniteDimensional ℝ V] (hγ : 0 < γ) (hT : γ*t (N+2) ≤ 1)
    (small : 6*c.b*τ ≤ 1/2) (hτ : τ ≤ restartThreshold g c γ u₀)

include sol data hγ hT small hτ

/-- The time-weighted dissipation and nodal mass error need only the initial
set of regularity inputs. -/
theorem velocity_convergence {n : ℕ} (hn : 1 ≤ n) (hN : n ≤ N+2) :
    let D := timeConstant g c γ u₀
    let e := err U ref
    nodalEnergy J cut t e n ≤ 4*D*g.grade^4*(k t n)^4*(t n)^(-(3:ℝ)) ∧
    ‖e n‖ ≤ Real.sqrt D*g.grade^2*(k t n)^2*(t n)^(-(2:ℝ)) := by
  intro D e
  have hD : 0 ≤ D := timeConstant_nonneg sol g c
  have h := nonlinear_convergence sol data hγ hT small hτ hn hN
  have ht : 0 < t n := by
    have h₁ := sol.inc 0 (by omega)
    rw [sol.origin] at h₁
    exact h₁.trans_le (nodes_mono sol.inc hn hN)
  have hg : τ*(t n)^α ≤ g.grade*k t n := by
    simpa only [Nat.sub_add_cancel hn] using g.lower (n-1) (by omega)
  obtain ⟨hm,he,_⟩ := combined_bounds J g cut e sol.origin sol.inc hN
  have mass := local_error_nodal_bound ht hD (hm.trans (he.trans h))
  rw [abs_of_nonneg (norm_nonneg _)] at mass
  have ed := (energy_control g cut J e ht.le).2.trans (mul_le_mul_of_nonneg_left h (by norm_num))
  have h₄ := local_step_power ht g.tau_pos hg 4 3
  have h₂ := local_step_power ht g.tau_pos hg 2 2
  norm_num only [Nat.cast_ofNat,Nat.cast_one,one_mul,pow_one] at h₄ h₂
  constructor
  · have hs := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ 4*D by positivity)
    change _ ≤ 4*(D*τ^4*(t n)^(4*α-3)) at ed
    linarith only [hs,ed]
  · have hs := mul_le_mul_of_nonneg_left h₂ (Real.sqrt_nonneg D)
    linarith only [mass,hs]

/-- The stronger gradient estimate uses the differentiable Stokes
reference and the spatial product estimates in GradientInputs. -/
theorem local_convergence (high : GradientInputs J B g cut U ref M F)
    {n : ℕ} (hn : 1 ≤ n) (hN : n ≤ N+2) :
    let D := timeConstant g c γ u₀
    let e := err U ref
    nodalEnergy J cut t e n ≤ 4*D*g.grade^4*(k t n)^4*(t n)^(-(3:ℝ)) ∧
    ‖e n‖ ≤ Real.sqrt D*g.grade^2*(k t n)^2*(t n)^(-(2:ℝ)) ∧
    ‖J.symm (e n)‖ ≤ Real.sqrt (gradientRate g c γ u₀ high.R high.D)*
      g.grade^2*(k t n)^2*(t n)^(-(5/2:ℝ)) ∧
    |SAV.error γ t S n| ≤ savConstant g c γ u₀*(k t n)^2 := by
  obtain ⟨h₁,h₂⟩ := velocity_convergence sol data hγ hT small hτ hn hN
  exact ⟨h₁,h₂,nodal_gradient_rate sol data high hγ hT small hτ hn hN,
    scalar_convergence sol data hγ hT small hτ hn hN⟩

/-- Add the spatial estimate in an ambient L² space. The linear isometry
places the discrete velocity and its semidiscrete reference in that space. -/
theorem total_error [NormedAddCommGroup W] [NormedSpace ℝ W] (ι : V →ₗᵢ[ℝ] W)
    {n : ℕ} (hn : 1 ≤ n) (hN : n ≤ N+2) (u : W) {C h ε : ℝ}
    (space : ‖ι (ref n)-u‖ ≤ C*h^(2-2*ε)*(t n)^(-1+ε)) :
    ‖ι (U n)-u‖ ≤ C*h^(2-2*ε)*(t n)^(-1+ε)+
      Real.sqrt (timeConstant g c γ u₀)*g.grade^2*(k t n)^2*(t n)^(-(2:ℝ)) := by
  have htime := (velocity_convergence sol data hγ hT small hτ hn hN).2
  have htriangle := norm_sub_le_norm_sub_add_norm_sub (ι (U n)) (ι (ref n)) u
  rw [← map_sub,ι.norm_map] at htriangle
  unfold err at htime
  linarith only [htriangle,space,htime]

end CNSAV.Paper
