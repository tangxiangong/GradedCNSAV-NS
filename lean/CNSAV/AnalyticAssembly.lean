import CNSAV.FrontProducts
import CNSAV.TailProducts
import CNSAV.InputEstimates

/-! Construction of the analytic inputs. The scalar constants involve
only the mass bound, uniform spatial constants, mesh grading constants,
time parameters and the common smooth approximation modulus. -/

namespace CNSAV.Paper
open scoped RealInnerProductSpace BigOperators
open DiscreteInitial

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {N n i j cut : ℕ} {t : ℕ → ℝ} {τ α K R C p γ a b ρ δ ε : ℝ}
    {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {Z : Seminorm ℝ V}
    {L D : V →ₗ[ℝ] V} {u₀ z : V} {u : ℝ → V} {U P : ℕ → V} {S : ℕ → ℝ}

/-- A single upper bound for the estimates of the two time segments.
The parameter δ is the common local high energy tolerance. -/
noncomputable def analyticCap (g : Grid N t τ α) (K R p a δ : ℝ) :=
  max (max (max 1 K) (max (K^2) (4*lateProduct g K R p a)))
    (max (max (frontCap g K R a) (tailCap g K R a))
      (max (max (earlyCap g K R p δ) (startCap g K R p δ))
        (max (embeddingCost g K R p a) (K*patchCap g K R/Real.sqrt a))))

/-- The continuation parameters fixed before the numerical solution is used. -/
noncomputable def controls (g : Grid N t τ α) (K R δ : ℝ) (hp : 1 < p) (ha : 0 < a) :
    Controls where
  R := analyticCap g K R p a δ
  b := max 0 (max (regularGrowth g K R a) (lateProduct g K R p a))
  a := a
  p := p
  one := (((le_max_left 1 K).trans (le_max_left _ _)).trans (le_max_left _ _))
  growth := le_max_left _ _
  separated := ha
  exponent := hp

/-- Projections of the common bound used in the energy estimates. -/
theorem cap_bounds (g : Grid N t τ α) (K R p a δ : ℝ) :
    let Q := analyticCap g K R p a δ
    ((1 ≤ Q ∧ K ≤ Q) ∧ K^2 ≤ Q ∧ 4*lateProduct g K R p a ≤ Q) ∧
    (frontCap g K R a ≤ Q ∧ tailCap g K R a ≤ Q) ∧
    (earlyCap g K R p δ ≤ Q ∧ startCap g K R p δ ≤ Q) ∧
    embeddingCost g K R p a ≤ Q ∧ K*patchCap g K R/Real.sqrt a ≤ Q := by
  intro Q
  simpa only [analyticCap,max_le_iff] using (show analyticCap g K R p a δ ≤ Q from le_rfl)

variable [FiniteDimensional ℝ V] {g : Grid N t τ α}
    (sol : WeightedTrajectory (N+2) cut t 1 γ u₀ J B U P S)
    (init : ‖u₀‖^2 ≤ R) (hγ : 0 < γ) (hT : γ*t (N+2) ≤ 1)
    (f : Flow J B u₀ u) (sp : Fractional J B Z L D p K) (pc : ∀ x, ‖x‖ ≤ K*‖J.symm x‖)
    (ha : 0 < a) (sep : a ≤ t (j-1))
    (w : Window g γ K R p (tolerance g) ρ C b) (hz : SmoothTest J B Z L u₀ z ρ C)
    (e : Early g L Z U j cut p δ (tolerance g)) (ht : t j ≤ b)
include sol init hγ hT f sp pc ha sep w hz e ht

/-- Assemble all inputs of the combined real-variable energy argument.
The time samples, means and mean loads are taken from one Galerkin flow.
The high test and the error-linear coefficient are the ones just proved
for the trajectory. -/
noncomputable def analyticInputsOfFlow :
    AnalyticInputs J B g (controls g K R δ sp.lower ha) cut j u₀ U (u ∘ t)
      (meanAt t u) (meanLoad B t u) P S γ := by
  let q := 1/g.nodeRatio
  let c := controls g K R δ sp.lower ha
  have hq : 0 < q := one_div_pos.mpr (zero_lt_one.trans_le g.nodeRatio_pos)
  have hc := cap_bounds g K R p a δ
  have hstage := (g.local_constants sp.one ((sq_nonneg _).trans init) (p := p)).2.2.2.1
  have hcost := (g.local_constants sp.one ((sq_nonneg _).trans init) (p := p)).2.2.2.2
  refine {
    strong := Z
    L := L
    upper := sp.upper.le
    stageFactor := stageCoeff p K q
    stageNonneg := zero_le_one.trans hstage
    productFactor := lateProduct g K R p a
    productNonneg := mul_nonneg hcost (sq_nonneg _)
    productGrowth := (le_max_right _ _).trans (le_max_right _ _)
    productRate := hc.1.2.2
    K := linearCoefficient g Z U u
    restart := e.starts
    before := e.before
    separation := sep
    initial := by rw [Function.comp_apply,sol.origin,f.initial]
    integrated := fun n _ hi => f.integrated (sol.inc n hi)
    startup := startup_inputs sol init hγ.le f sp e hc.2.2.1.2
    poincare := fun x => (dual_poincare pc (zero_le_one.trans sp.one) x).trans
      (mul_le_mul_of_nonneg_right hc.1.1.2 (norm_nonneg _))
    front := ?_
    tail := fun _ lo hi prev => tail_products sol init hγ.le f g sp.toVelocityEstimates ha
      e.starts e.before sep lo hi prev hc.2.1.2
    highStart := ?_
    interpolation := fun _ lo hi => separated_interpolation sol init f g ha sep sp e.before
      lo hi hc.2.2.2.1
    regularity := ?_
  }
  · intro n lo hi prev
    obtain ⟨hy,hg⟩ := front_growth sol init f sp.toVelocityEstimates ha sep w hz e ht lo hi prev
    exact ⟨front_products sol init f sp.toVelocityEstimates hγ.le lo (hi.trans_le sol.last)
      hy hc.2.1.1,hg.trans (add_le_add le_rfl ((le_max_left _ _).trans (le_max_right _ _)))⟩
  · intro i lo hi
    have h := (e.nodal sol init hγ.le sp (by have := e.starts; omega : 1 ≤ i) hi).1
    have hi' := hi.trans (e.before.trans sol.last)
    have h₀ : 0 ≤ ∑ n ∈ Finset.range i, k t (n+1)*‖J.symm (U (n+1))‖^2 :=
      Finset.sum_nonneg (fun n hn => mul_nonneg (sub_nonneg.mpr
        (sol.inc n ((Finset.mem_range.mp hn).trans_le hi')).le) (sq_nonneg _))
    exact ((le_add_of_nonneg_right h₀).trans h).trans hc.2.2.1.1
  · intro n lo hi prev
    let W := stageValue cut t U (n+1)
    have hd : 0 < clipped cut t (n+1) :=
      ha.trans_le (separated_time (i := min (n+1) cut) sol sep
        (by have := e.before; omega) (by omega))
    have hD : 0 ≤ ⟪L (stokesOperator J W),L W⟫ := by
      rw [sp.toPowerScale.stiffness]; positivity
    exact ⟨hD,sp.toPowerScale.high_test W hd hq,‖D (velocityForce B γ t S U P n)‖,
      sp.toPowerScale.test _ W,regular_product sol init hγ.le f sp g hT ha e.starts sep lo hi prev⟩

end CNSAV.Paper
