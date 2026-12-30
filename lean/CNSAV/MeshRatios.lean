import CNSAV.EquivalentStart

/-! All mesh comparisons of the grading paragraph, including both interval ratios and a uniform positive lower bound on adjacent time ratios. -/

namespace CNSAV.Paper
open scoped BigOperators

namespace Grading
variable {N : ℕ} {t : ℕ → ℝ} {τ α G : ℝ}

/-- Mesh properties with a common constant independent of the
number of intervals. G includes the fixed terminal-time normalization. -/
structure Ratios (N : ℕ) (t : ℕ → ℝ) (τ α G : ℝ) : Prop where
  /-- The earliest interval is comparable to the specified power. -/
  first : t 1 ≤ G^(1/(1-α))*τ^(1/(1-α)) ∧ τ^(1/(1-α)) ≤ G^(1/(1-α))*t 1
  /-- Both right-endpoint estimates hold starting at interval one. -/
  powers : ∀ i < N+2, k t (i+1) ≤ factor G α*τ*(t (i+1))^α ∧
    τ*(t (i+1))^α ≤ factor G α*k t (i+1)
  /-- Both directions of comparison of successive intervals. -/
  neighbors : ∀ i < N+1, let M := (factor G α)^2*((ratio G)^2)^α
    k t (i+2) ≤ M*k t (i+1) ∧ k t (i+1) ≤ M*k t (i+2)
  /-- Upper bound across two time levels, with the reverse
  inequality supplied by increasing nodes. -/
  two : ∀ i < N, t (i+1) ≤ t (i+3) ∧ t (i+3) ≤ (ratio G)^2*t (i+1)
  /-- A positive lower bound for the adjacent time ratios. -/
  uniform : 0 < (ratio G)⁻¹ ∧ ∀ i, 1 ≤ i → i < N+2 →
    (ratio G)⁻¹ ≤ t i/t (i+1) ∧ t i/t (i+1) < 1
  /-- Two-sided estimate on the number of time steps. -/
  length : t (N+2) ≤ ((N+2:ℕ):ℝ)*τ ∧
    ((N+2:ℕ):ℝ)*τ ≤ factor G α*(t (N+2))^(1-α)/(1-α)

/-- Derive every comparison from the weak first-power normalization,
including when the later steps are not monotone. -/
theorem ratios (g : Grading N t τ α G) : Ratios N t τ α G := by
  have hr : 1 ≤ ratio G := le_add_of_nonneg_right (sq_nonneg _)
  have hp := zero_lt_one.trans_le hr
  refine ⟨g.comparable,fun _ h => g.right_node h,?_,?_,⟨inv_pos.mpr hp,?_⟩,g.count⟩
  · intro i hi
    have h₁ := g.time_pos (by omega : 1 ≤ i+1) (by omega)
    have h₂ := g.time_pos (by omega : 1 ≤ i+2) (by omega)
    have he : t (i+2) ≤ ratio G*t (i+1) := g.adjacent (by omega : 1 ≤ i+1) (by omega)
    have hr' : ratio G ≤ (ratio G)^2 := by
      rw [sq]
      exact le_mul_of_one_le_left hp.le hr
    constructor
    · exact g.step_pair (by omega : i+1 < N+2) (by omega : i < N+2)
        (he.trans (mul_le_mul_of_nonneg_right hr' h₁.le))
    · exact g.step_pair (by omega : i < N+2) (by omega : i+1 < N+2)
        ((g.inc (i+1) (by omega)).le.trans (le_mul_of_one_le_left h₂.le (hr.trans hr')))
  · intro i hi
    exact ⟨nodes_mono g.inc (by omega : i+1 ≤ i+3) (by omega),(g.node_pair i hi).2⟩
  intro i lo hi
  have ht := g.time_pos (Nat.succ_pos i) hi
  refine ⟨?_,(div_lt_one ht).mpr (g.inc i hi)⟩
  rw [le_div_iff₀ ht,inv_mul_le_iff₀ hp]
  exact g.adjacent lo hi

end Grading

end CNSAV.Paper
