import CNSAV.Window

/-! The initial high-energy and mass budgets vanish with the requested accuracy. -/

namespace CNSAV.Paper
open scoped RealInnerProductSpace BigOperators
open LocalLoad DiscreteInitial

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {N n cut : ℕ} {t : ℕ → ℝ} {τ α K R C p γ a b ρ δ ε : ℝ}
    {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {Z : Seminorm ℝ V}
    {L D : V →ₗ[ℝ] V} {u₀ : V} {u : ℝ → V} {U P : ℕ → V} {S : ℕ → ℝ}

/-- One comparison tolerance controls two strong coefficients as well
as the distance to the projected datum through a smooth comparison. -/
noncomputable def prefixAccuracy (ε : ℝ) := min 1 (ε/3)

/-- The proof spends at most a third of the requested accuracy on
each comparison term. -/
theorem accuracy_bounds (hε : 0 < ε) :
    0 < prefixAccuracy ε ∧ prefixAccuracy ε ≤ 1 ∧ 3*prefixAccuracy ε ≤ ε :=
  ⟨lt_min zero_lt_one (by positivity),min_le_left _ _,
    by linarith only [show prefixAccuracy ε ≤ ε/3 from min_le_right _ _]⟩

/-- A normalized accuracy guarantees a small mass radius and a small
weighted maximum, with no use of a mesh inverse estimate. -/
theorem Window.small_budget {g : Grid N t τ α}
    (w : Window g γ K R p ε ρ C b) (hK : 1 ≤ K) (hR : 0 ≤ R) (hp : 1 < p)
    (he : ε ≤ 1) :
    ρ ≤ ε ∧ localLimit g K R p ε ≤ ε := by
  have h₀ := w.tolerance.le
  have h₁ : ε^2 ≤ ε := by rw [sq]; exact mul_le_of_le_one_right h₀ he
  have hf : 1 ≤ referenceFactor g K R := le_add_of_nonneg_left (by positivity)
  refine ⟨((le_mul_of_one_le_left w.pos.le hf).trans w.ref).trans h₁,?_⟩
  have hex : 0 ≤ 1-1/p := sub_nonneg.mpr
    ((one_div_le_one_div_of_le zero_lt_one hp.le).trans_eq (one_div_one))
  have hsc : 1 ≤ strongCost K R p :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le hK
      (Real.one_le_rpow (le_add_of_nonneg_left hR) hex))
  have ho : 1 ≤ oldCost g K R p :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ g.history_one))
      g.nodeRatio_pos) hsc
  obtain ⟨_,hc,hg,_⟩ := g.local_constants hK hR (p := p)
  let m := min (ε^2) (localGain g/(2*localCost g K R p))
  have hm : 0 ≤ m := le_min (sq_nonneg _) (by positivity)
  have hl : m/oldCost g K R p ≤ ε := (div_le_self hm ho).trans ((min_le_left _ _).trans h₁)
  exact (Real.rpow_le_self_of_le_one (div_nonneg hm (zero_le_one.trans ho))
    (hl.trans he) hp.le).trans hl

end CNSAV.Paper
