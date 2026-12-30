import CNSAV.LocalTest
import CNSAV.EulerStarts

/-! Order of choices for the small interval. The approximation radius
does not depend on any smooth-test constant. Only after choosing the
radius do we evaluate the common approximation modulus and fix a time. -/

namespace CNSAV.Paper
open scoped RealInnerProductSpace BigOperators
open DiscreteInitial

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {N n i j cut : ℕ} {t : ℕ → ℝ} {τ α K R C p γ a b ρ δ ε : ℝ}
    {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {Z : Seminorm ℝ V}
    {L D : V →ₗ[ℝ] V} {u₀ z : V} {u : ℝ → V} {U P : ℕ → V} {S : ℕ → ℝ}

/-- Cost of a starting high norm and the local stage expenditure. -/
noncomputable def startCost (g : Grid N t τ α) (K R p : ℝ) :=
  (1+g.grade^2)^p*(eulerCost K R)^2+localCost g K R p

/-- Sufficient coefficient on the mass distance in the comparison
of the smoothed solution and its mean with a smooth test. -/
noncomputable def referenceFactor (g : Grid N t τ α) (K R : ℝ) :=
  4*K*(|patchCap g K R|+1)+1

/-- The approximation precision is fixed before evaluating its modulus. -/
noncomputable def precision (g : Grid N t τ α) (K R p ε : ℝ) :=
  min 1 (min (1/(4*K)) (min (ε^2/referenceFactor g K R)
    (Real.sqrt (localLimit g K R p ε/(1+|startCost g K R p|)))))

/-- Cost of a smooth test in the reference mass comparison. -/
noncomputable def referenceCost (K R C : ℝ) :=
  let A := Flow.pointCap 2 K R
  4*(A+K*A^2)*C

/-- A common coefficient for the smooth test in the two trajectories
and their strong norm estimates. -/
noncomputable def windowCost (g : Grid N t τ α) (γ K R C : ℝ) :=
  max (max 1 |C|) (max (2*C^2) (max |comparisonCost g γ R C| |referenceCost K R C|))

/-- Length of the initial interval used only for the proof. It is
strictly less than half the prescribed physical switching time d. -/
noncomputable def proofTime (g : Grid N t τ α) (d γ K R p ε : ℝ) (m : ℝ → ℝ) :=
  let ρ := precision g K R p ε
  min (d/4) (min 1 ((ρ^2/windowCost g γ K R (m ρ))^2))

/-- Scalar inequalities used in the uniform small-time arguments. -/
structure Window (g : Grid N t τ α) (γ K R p ε ρ C b : ℝ) : Prop where
  /-- Positive tolerance for the historical and mean strong norms. -/
  tolerance : 0 < ε
  /-- Positive mass approximation accuracy. -/
  pos : 0 < ρ
  /-- The accuracy is at most one. -/
  one : ρ ≤ 1
  /-- Rough part of the predictor can be absorbed. -/
  absorb : K*(2*ρ) ≤ 1/2
  /-- Higher norm and stage costs fit in the initial budget. -/
  budget : startCost g K R p*ρ^2 ≤ localLimit g K R p ε
  /-- Smallness for the reference mass comparison. -/
  ref : referenceFactor g K R*ρ ≤ ε^2
  /-- Time bound needed in the two Euler steps. -/
  time : b ≤ 1
  /-- Smooth comparison errors fit in the mass budget. -/
  cost : ∀ s, 0 ≤ s → s ≤ b → windowCost g γ K R C*Real.sqrt s ≤ ρ^2

/-- All scalar choices for a shared modulus and a fixed physical switch.
The approximation modulus is arbitrary and need not have a known rate. -/
theorem choose_window (g : Grid N t τ α) {d : ℝ} (m : ℝ → ℝ)
    (hK : 1 ≤ K) (hR : 0 ≤ R) (hp : 1 < p) (hε : 0 < ε) (hd : 0 < d) (γ : ℝ) :
    let ρ := precision g K R p ε
    let b := proofTime g d γ K R p ε m
    0 < b ∧ b < d/2 ∧ Window g γ K R p ε ρ (m ρ) b := by
  intro ρ b
  obtain ⟨ho,hc,hg,_,_⟩ := g.local_constants hK hR (p := p)
  have hl : 0 < localLimit g K R p ε :=
    (uniform_local_bounds (zero_lt_one.trans hp) ho hc hg hε).1
  have hF : 0 < referenceFactor g K R := by unfold referenceFactor; positivity
  have hρ : 0 < ρ := by unfold ρ precision; positivity
  let A := windowCost g γ K R (m ρ)
  have hA : 0 < A := zero_lt_one.trans_le
    ((le_max_left _ _).trans (le_max_left _ _))
  have hb : 0 < b := lt_min (by positivity) (lt_min zero_lt_one (sq_pos_of_pos
    (div_pos (sq_pos_of_pos hρ) hA)))
  have hb' : b ≤ min 1 ((ρ^2/A)^2) := min_le_right _ _
  have hh : ρ ≤ 1 ∧ ρ ≤ 1/(4*K) ∧ ρ ≤ ε^2/referenceFactor g K R ∧
      ρ ≤ Real.sqrt (localLimit g K R p ε/(1+|startCost g K R p|)) := by
    simpa only [precision,le_min_iff] using (show ρ ≤ precision g K R p ε from le_rfl)
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hh
  refine ⟨hb,(min_le_left _ _).trans_lt (by linarith),hε,hρ,h₀,?_,?_,?_,hb'.trans
    (min_le_left _ _),?_⟩
  · linarith only [(le_div_iff₀ (by positivity : 0 < 4*K)).mp h₁]
  · have h := pow_le_pow_left₀ hρ.le h₃ 2
    rw [Real.sq_sqrt (by positivity),le_div_iff₀ (by positivity)] at h
    exact (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (le_add_of_nonneg_left zero_le_one)) (sq_nonneg ρ)).trans (by rwa [mul_comm])
  · rw [mul_comm]
    exact (le_div_iff₀ hF).mp h₂
  · intro s _ hs
    have h := Real.sqrt_le_sqrt (hs.trans (hb'.trans (min_le_right _ _)))
    rw [Real.sqrt_sq (by positivity),le_div_iff₀ hA,mul_comm] at h
    exact h

variable {g : Grid N t τ α} (w : Window g γ K R p ε ρ C b)
include w

/-- Costs that vanish linearly or as a square root are both uniformly
small on the selected interval. -/
theorem Window.bounds {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ b) :
    Real.sqrt s*C ≤ ρ ∧ comparisonCost g γ R C*s ≤ ρ^2 ∧
    referenceCost K R C*Real.sqrt s ≤ ρ^2 ∧ max C (2*C^2)*s ≤ ρ^2 := by
  let A := windowCost g γ K R C
  have hA : (1 ≤ A ∧ |C| ≤ A) ∧ (2*C^2 ≤ A ∧
      (|comparisonCost g γ R C| ≤ A ∧ |referenceCost K R C| ≤ A)) := by
    simpa only [windowCost,max_le_iff] using (show windowCost g γ K R C ≤ A from le_rfl)
  have ha := zero_le_one.trans hA.1.1
  have hc := (le_abs_self C).trans hA.1.2
  have ht : s ≤ Real.sqrt s := by
    apply Real.le_sqrt_of_sq_le
    exact pow_two s ▸ mul_le_of_le_one_right hs (hs'.trans w.time)
  have hb := w.cost s hs hs'
  refine ⟨?_,(mul_le_mul ((le_abs_self _).trans hA.2.2.1) ht hs ha).trans hb,
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hA.2.2.2) (Real.sqrt_nonneg _)).trans hb,
    (mul_le_mul (max_le hc hA.2.1) ht hs ha).trans hb⟩
  rw [mul_comm]
  exact ((mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)).trans hb).trans
    (by nlinarith [w.one,w.pos])

end CNSAV.Paper
