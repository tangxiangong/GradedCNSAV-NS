import CNSAV.UniformRates
import CNSAV.NodalStability

/-! The seven assertions of the temporal theorem, with mesh-independent
coefficients and the actual midpoint of each interval. -/

namespace CNSAV.Paper
open scoped RealInnerProductSpace BigOperators
open DiscreteInitial

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {N n i j cut : ℕ} {t : ℕ → ℝ} {τ α K R C p γ a b ρ δ ε : ℝ}
    {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {Z : Seminorm ℝ V}
    {L D : V →ₗ[ℝ] V} {u₀ z : V} {u : ℝ → V} {U P : ℕ → V} {S : ℕ → ℝ}

/-- Constants for the seven different normalizations of the error and
stability statements. None of the fields contains a velocity space. -/
structure TimeConstants where
  /-- Weighted gradient maximum and full nodal dissipation. -/
  stability : ℝ
  /-- Combined error squared and its dissipation. -/
  energy : ℝ
  /-- Velocity in the mass norm. -/
  mass : ℝ
  /-- Velocity in the Dirichlet norm. -/
  gradient : ℝ
  /-- Exponential scalar at the nodes. -/
  scalar : ℝ
  /-- Velocity stage minus the reference at the true midpoint. -/
  midpoint : ℝ
  /-- Integrated midpoint gradient over any suffix. -/
  integrated : ℝ

/-- Explicit uniform constants for the final time estimates, evaluated at
the common mass bound instead of the projected datum. -/
noncomputable def timeConstants (g : Grid N t τ α) (c : Controls) (γ K R X Y : ℝ) :
    TimeConstants :=
  let A := timeConstant g c γ (Real.sqrt R)
  let G := Real.sqrt (gradientRate g c γ (Real.sqrt R) X Y)*g.grade^2
  let M := midCost g K R
  let D := 8*A+2*(M*g.startGrade^4+M*g.grade^4/(4*α-3))
  { stability := c.R^2+c.R+2*t (N+2)*(1+c.R)^2
    energy := 4*A*g.grade^4
    mass := Real.sqrt A*g.grade^2
    gradient := G
    scalar := savConstant g c γ (Real.sqrt R)
    midpoint := G*(1+g.grade^4*g.nodeRatio^(5/2:ℝ))+midCap g K R
    integrated := Real.sqrt (D/(4-4*α))*g.grade^2 }

variable [FiniteDimensional ℝ V]

/-- Simultaneous temporal conclusions on all steps, quantified over all
positive nodes in order to include the two starts. -/
structure TimeRates (J : H ≃L[ℝ] V) (N cut : ℕ) (t : ℕ → ℝ) (γ : ℝ)
    (U : ℕ → V) (S : ℕ → ℝ) (u : ℝ → V) (c : TimeConstants) : Prop where
  /-- The same constant bounds every term in the maximum plus the full sum. -/
  stable : ∀ m, 1 ≤ m → m ≤ N+2 →
    t m*‖J.symm (U m)‖^2+(∑ n ∈ Finset.range (N+2), k t (n+1)*‖J.symm (U (n+1))‖^2)
      ≤ c.stability
  /-- Weighted negative norm, mass norm and the accumulated mass and stage terms. -/
  combined : ∀ m, 1 ≤ m → m ≤ N+2 →
    nodalEnergy J cut t (err U (u ∘ t)) m ≤ c.energy*(k t m)^4*(t m)^(-(3:ℝ))
  /-- Nodal mass error. -/
  velocity : ∀ m, 1 ≤ m → m ≤ N+2 →
    ‖U m-u (t m)‖ ≤ c.mass*(k t m)^2*(t m)^(-(2:ℝ))
  /-- Nodal gradient error. -/
  gradient : ∀ m, 1 ≤ m → m ≤ N+2 →
    ‖J.symm (U m-u (t m))‖ ≤ c.gradient*(k t m)^2*(t m)^(-(5/2:ℝ))
  /-- Scalar error with no singular time weight. -/
  scalar : ∀ m, 1 ≤ m → m ≤ N+2 → |S m-exactSAV γ (t m)| ≤ c.scalar*(k t m)^2
  /-- Pointwise midpoint gradient error for the computed velocity stage. -/
  midpoint : ∀ m, 1 ≤ m → m ≤ N+2 →
    ‖J.symm (stageValue cut t U m-midAt t u m)‖ ≤ c.midpoint*(k t m)^2*(t m)^(-(5/2:ℝ))
  /-- Integrated gradient error of the stages against actual midpoints. -/
  integrated : ∀ m, 1 ≤ m → m ≤ N+2 →
    Real.sqrt (∑ i ∈ Finset.Icc m (N+2), k t i*‖J.symm (stageValue cut t U i-midAt t u i)‖^2)
      ≤ c.integrated*(k t m)^2*(t m)^(-(2:ℝ))

variable {g : Grid N t τ α} {c : Controls}
    (sol : WeightedTrajectory (N+2) cut t 1 γ u₀ J B U P S)
    (data : AnalyticInputs J B g c cut j u₀ U (u ∘ t) (meanAt t u) (meanLoad B t u) P S γ)
    (high : GradientInputs J B g cut U (u ∘ t) (meanAt t u) (meanLoad B t u))
    (init : ‖u₀‖^2 ≤ R) (hγ : 0 < γ) (hT : γ*t (N+2) ≤ 1)
    (small : 6*c.b*τ ≤ 1/2) (hτ : τ ≤ restartThreshold g c γ (Real.sqrt R))
    (f : Flow J B u₀ u) (prod : Flow.Products J B K)
include sol data high init hγ hT small hτ f prod

/-- Apply the actual energy estimates, replacing projected masses throughout.
The last four premises are the ones used by the nodal stability argument. -/
theorem time_rates (hN : 0 < N)
    (early : ∀ i, 1 ≤ i → i ≤ j → data.high i+
      ∑ n ∈ Finset.range i, k t (n+1)*‖J.symm (U (n+1))‖^2 ≤ c.R)
    (earlyGradient : ∀ i, 1 ≤ i → i ≤ j → t i*‖J.symm (U i)‖^2 ≤ c.R*data.high i)
    (embedding : ∀ v, ‖J.symm v‖ ≤ data.strong v)
    (regular : ∀ i, j < i → i ≤ N+2 → ‖J.symm (u (t i))‖ ≤ c.R) :
    TimeRates J N cut t γ U S u (timeConstants g c γ K R high.R high.D) := by
  have mono := uniform_rates sol init g c
  have h := hτ.trans mono.threshold
  have hr := mono.gradient high.R high.D (zero_le_one.trans high.one) high.positive
  have hlocal (m) (hm : 1 ≤ m) (hi : m ≤ N+2) :=
    local_convergence sol data hγ hT small h high hm hi
  have hs (m : ℕ) (hi : m ≤ N+2) : 0 ≤ t m := sol.time_nonneg hi
  have hg := zero_le_one.trans g.nodeRatio_pos
  refine ⟨nodal_stability sol data hγ hT small h early earlyGradient embedding regular,
    ?_,?_,?_,?_,?_,?_⟩
  · intro m hm hi
    have ht := hs m hi
    apply (hlocal m hm hi).1.trans
    change _ ≤ 4*timeConstant g c γ (Real.sqrt R)*g.grade^4*(k t m)^4*(t m)^(-(3:ℝ))
    gcongr
    exact mono.time
  · intro m hm hi
    have ht := hs m hi
    apply (hlocal m hm hi).2.1.trans
    change _ ≤ Real.sqrt (timeConstant g c γ (Real.sqrt R))*g.grade^2*(k t m)^2*(t m)^(-(2:ℝ))
    gcongr
    exact mono.time
  · intro m hm hi
    have ht := hs m hi
    apply (hlocal m hm hi).2.2.1.trans
    change _ ≤ Real.sqrt (gradientRate g c γ (Real.sqrt R) high.R high.D)*
      g.grade^2*(k t m)^2*(t m)^(-(5/2:ℝ))
    gcongr
  · intro m hm hi
    exact (hlocal m hm hi).2.2.2.trans (mul_le_mul_of_nonneg_right mono.sav (sq_nonneg _))
  · intro m hm hi
    obtain ⟨n,rfl⟩ : ∃ n, m=n+1 := ⟨m-1,by omega⟩
    have ht := (sol.time_nonneg (by omega : n ≤ N+2)).trans_lt (sol.inc n hi)
    have hmid := midpoint_power ht (f.midpoint sol prod init g hi)
    apply (pointwise_midpoint_gradient sol data high hγ hT small h (midAt t u) hm hi hmid).trans
    dsimp only [timeConstants]
    gcongr
  · have hM : 0 ≤ midCost g K R := by unfold midCost; positivity
    obtain ⟨start,regular⟩ := f.midpoint_cost sol prod init g hN
    intro m hm hi
    have ht := hs m hi
    have hα : 0 < 4-4*α := by linarith [g.alphaUpper]
    apply (midpoint_gradient_convergence sol data hγ hT small h (midAt t u) hM
      start regular m hm hi).trans
    dsimp only [timeConstants]
    gcongr
    exact mono.time

end CNSAV.Paper
