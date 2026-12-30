import CNSAV.GradedTail

/-! Exact normalization and refinement of the constructed
time partitions, with constants independent of the final step. -/

namespace CNSAV.Paper
open Set Filter
open scoped Topology RealInnerProductSpace
variable {T α A : ℝ} {m n : ℕ}
variable {τ : ℝ}
namespace Schedule

/-- Any sufficiently small requested maximum step can be
realized at the prescribed T without weakening the startup equality. -/
theorem realize (ht : 0 < T) (lo : (3:ℝ)/4 < α) (hi : α < 1) (hk : 0 < τ)
    (hk' : τ ≤ 1) (hf : 6*τ ≤ T) :
    ∃ g : Schedule T α 2, g.size=τ := by
  have hl : 0 ≤ α := by linarith
  obtain ⟨n,h₁,h₂⟩ := stopping_index ht hk hl hi hk' hf
  let t := fitted T α τ n
  have h₀ : t 0=0 := by rw [show t=fitted T α τ n from rfl,fitted]
  have h₃ : t 1=τ^((1:ℝ)/(1-α)) := by
    change fitted T α τ n (0+1)=_
    rw [fitted,if_pos (Nat.zero_le _),raw]
  have good (i : ℕ) (hi : 1 ≤ i) (hi' : i < n+2+2) : GoodStep T α τ (t i) (t (i+1)) :=
    good_fitted ht hk hl (by assumption) hf h₁ h₂ hi hi'
  have inc (i : ℕ) (hi : i < n+2+2) : t i < t (i+1) := by
    cases i with
    | zero => rw [h₀,h₃]; positivity
    | succ i => exact (good _ (by omega) hi).1
  have mx (i : ℕ) (hi' : i < n+2+2) : t (i+1)-t i ≤ τ := by
    cases i with
    | zero => rw [h₀,h₃,sub_zero]; exact first_le hk hk' hl hi
    | succ i => exact (good _ (by omega) hi').2.1
  have hlast : t (n+3+1)-t (n+3)=τ ∧ t (n+2+2)=T := fitted_last _ _ _ _
  have hm : meshStep (n+2) t=τ := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ (fun i h => mx _ (Finset.mem_range.mp h))
    · exact hlast.1.ge.trans (Finset.le_sup' (fun i => t (i+1)-t i)
        (Finset.mem_range.mpr (show n+3 < n+2+2 by omega)))
  have partition : Partition (n+2) t (meshStep (n+2) t) α 2 T := by
    rw [hm]
    exact ⟨by omega,h₀,hlast.2,inc,lo,hi,by norm_num,mx,h₃,
      fun i a b => (good i a b).2.2.1,fun i a b => (good i a b).2.2.2⟩
  exact ⟨⟨n+2,t,partition⟩,hm⟩

/-- A refining sequence exists for every allowed exponent and
every fixed positive terminal time, with the common grading factor two. -/
theorem refining (ht : 0 < T) (lo : (3:ℝ)/4 < α) (hi : α < 1) :
    ∃ g : ℕ → Schedule T α 2, Tendsto (fun n => (g n).size) atTop (𝓝 0) := by
  let τ := fun n : ℕ => min (T/6) (1/((n:ℝ)+1))
  have h (n : ℕ) : ∃ g : Schedule T α 2, g.size=τ n := by
    have hp : 0 < τ n := by unfold τ; positivity
    have hu : τ n ≤ 1 := (min_le_right _ _).trans (by
      rw [div_le_iff₀ (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n])
    have hb : τ n ≤ T/6 := min_le_left _ _
    exact realize ht lo hi hp hu (by linarith only [hb])
  choose g hg using h
  refine ⟨g,?_⟩
  simp_rw [hg]
  have he := (tendsto_const_nhds (x := T/6)).min tendsto_one_div_add_atTop_nhds_zero_nat
  rwa [min_eq_right (by positivity : 0 ≤ T/6)] at he

end Schedule

end CNSAV.Paper
