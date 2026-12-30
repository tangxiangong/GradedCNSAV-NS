import CNSAV.ContinuationAssembly
import CNSAV.Switch

/-! The temporal theorem from the left-endpoint grading hypothesis, a
fixed physical cutoff, the discrete spatial estimates and a common
modulus for approximating the fixed datum. -/

namespace CNSAV.Paper
open scoped RealInnerProductSpace BigOperators
open DiscreteInitial

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {N n i j cut : ℕ} {t : ℕ → ℝ} {τ α K R C p γ a b ρ δ ε : ℝ}
    {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {Z : Seminorm ℝ V}
    {L D : V →ₗ[ℝ] V} {u₀ z : V} {u : ℝ → V} {U P : ℕ → V} {S : ℕ → ℝ}
variable {A T d : ℝ}

/-- Actual maximum step of the partition with N+2 intervals. -/
noncomputable def meshStep (N : ℕ) (t : ℕ → ℝ) :=
  (Finset.range (N+2)).sup' ⟨0,Finset.mem_range.mpr (by omega)⟩ (fun i => t (i+1)-t i)

/-- It suffices to check the two grading inequalities, the initial
step and the elementary grid data when the scale is the maximum step. -/
theorem partition_of_mesh (N : ℕ) (t : ℕ → ℝ) (hN : 0 < N)
    (zero : t 0=0) (final : t (N+2)=T) (inc : ∀ i < N+2, t i < t (i+1))
    (lo : (3:ℝ)/4 < α) (hi : α < 1) (one : 1 ≤ A)
    (first : t 1=(meshStep N t)^(1/(1-α)))
    (upper : ∀ i, 1 ≤ i → i < N+2 → t (i+1)-t i ≤ A*(t i/T)^α*meshStep N t)
    (lower : ∀ i, 1 ≤ i → i < N+2 → (t i/T)^α*meshStep N t ≤ A*(t (i+1)-t i)) :
    Partition N t (meshStep N t) α A T :=
  ⟨hN,zero,final,inc,lo,hi,one,fun _ h => Finset.le_sup'
    (fun i => t (i+1)-t i) (Finset.mem_range.mpr h),first,upper,lower⟩

/-- The permitted maximum time step and seven rate coefficients. -/
structure TimeChoice where
  /-- Simultaneous sufficient upper bound for all time step restrictions. -/
  step : ℝ
  /-- The maximum step threshold is strictly positive. -/
  positive : 0 < step
  /-- Constants for the nodal and midpoint estimates. -/
  rates : TimeConstants

/-- All three restrictions on the time step combined as a single number. -/
noncomputable def stepLimit (g : Grid N t τ α) (c : Controls) (γ R b : ℝ) :=
  min (b/4) (min (1/(12*(1+c.b))) (restartThreshold g c γ (Real.sqrt R)))

/-- Evaluate the proof's scalar choices from the common mesh and data
bounds. No spatial dimension, mesh size, or inverse inequality enters. -/
noncomputable def timeChoice (g : Grid N t τ α) (γ : ℝ) (m : ℝ → ℝ)
    (hK : 1 ≤ K) (hR : 0 ≤ R) (hp : 1 < p) (hd : 0 < d) : TimeChoice :=
  let b := proofTime g d γ K R p (tolerance g) m
  let δ := localLimit g K R p (tolerance g)
  have hb : 0 < b := (choose_window g m hK hR hp g.tolerance_spec.2.1 hd γ).1
  have ha : 0 < b/2 := half_pos hb
  let c := controls g K R δ hp ha
  { step := stepLimit g c γ R b
    positive := by
      have h := c.growth
      exact lt_min (by positivity) (lt_min (by positivity) (threshold_pos g c _ _))
    rates := closedConstants g γ K R δ hp ha }

/-- Actual step restrictions recovered from the given scalar threshold. -/
theorem step_conditions {g : Grid N t τ α} {c : Controls}
    (small : τ ≤ stepLimit g c γ R b) :
    τ ≤ b/4 ∧ 6*c.b*τ ≤ 1/2 ∧ τ ≤ restartThreshold g c γ (Real.sqrt R) := by
  have h := c.growth
  rw [stepLimit,le_min_iff,le_min_iff,le_div_iff₀ (by positivity : 0 < 12*(1+c.b))] at small
  exact ⟨small.1,by linarith only [g.tau_pos,small.2.1],small.2.2⟩

variable [FiniteDimensional ℝ V]

/-- Temporal part of the paper's convergence theorem. The only velocity
inputs are the spatial estimates and uniform smooth approximation, the
Galerkin equation and the scheme. Both switches, the means, their
regularity, and the two kinds of error inputs are constructed internally. -/
theorem Partition.temporal (r : Partition N t τ α A T) (hd : 0 < d) (hdT : d < T)
    (m : ℝ → ℝ) (sp : Fractional J B Z L D p K) (pc : ∀ x, ‖x‖ ≤ K*‖J.symm x‖)
    (init : ‖u₀‖^2 ≤ R) (approx : Approximable J B Z L u₀ m)
    (f : Flow J B u₀ u)
    (sol : WeightedTrajectory (N+2) (cutoff N t d) t 1 (1/T) u₀ J B U P S) :
    let choice := timeChoice r.grading.grid (1/T) m sp.one ((sq_nonneg _).trans init) sp.lower hd
    τ ≤ choice.step → TimeRates J N (cutoff N t d) t (1/T) U S u choice.rates := by
  let g := r.grading.grid
  let b := proofTime g d (1/T) K R p (tolerance g) m
  let δ := localLimit g K R p (tolerance g)
  let ρ := precision g K R p (tolerance g)
  have win := choose_window g m sp.one ((sq_nonneg _).trans init) sp.lower
    g.tolerance_spec.2.1 hd (1/T)
  have hb : 0 < b := win.1
  have hbd : b < d := win.2.1.trans (half_lt_self hd)
  have ha : 0 < b/2 := half_pos hb
  let c := controls g K R δ sp.lower ha
  intro choice small
  obtain ⟨fine,growth,restart⟩ := step_conditions (g := g) (c := c) (R := R)
    (γ := 1/T) (b := b) small
  obtain ⟨lo,_,sep,ht,_⟩ := r.crossing (hbd.trans hdT) fine
  obtain ⟨z,hz⟩ := approx ρ win.2.2.pos
  exact closed_rates sol init r.damping.1 f sp r.damping.2.le pc r.regular ha
    lo (r.nested (hbd.trans hdT) hbd.le) sep.le ht win.2.2 hz growth restart

/-- Existence of the Galerkin curve and a fully discrete trajectory with
the temporal rates. The exponential scalar and both step weights are the
ones in WeightedTrajectory throughout. -/
theorem Partition.time_solution (r : Partition N t τ α A T) (hd : 0 < d) (hdT : d < T)
    (m : ℝ → ℝ) (sp : Fractional J B Z L D p K) (pc : ∀ x, ‖x‖ ≤ K*‖J.symm x‖)
    (init : ‖u₀‖^2 ≤ R) (approx : Approximable J B Z L u₀ m)
    (skew : ∀ x y, ⟪B x y,y⟫=0) :
    let choice := timeChoice r.grading.grid (1/T) m sp.one ((sq_nonneg _).trans init) sp.lower hd
    ∃ u U P S, Flow J B u₀ u ∧
      WeightedTrajectory (N+2) (cutoff N t d) t 1 (1/T) u₀ J B U P S ∧
      (τ ≤ choice.step → TimeRates J N (cutoff N t d) t (1/T) U S u choice.rates) := by
  obtain ⟨u,f,_⟩ := Flow.exists_unique J B skew u₀
  obtain ⟨U,P,S,sol⟩ := r.trajectory J B skew u₀ hdT
  exact ⟨u,U,P,S,f,sol,r.temporal hd hdT m sp pc init approx f sol⟩

end CNSAV.Paper
