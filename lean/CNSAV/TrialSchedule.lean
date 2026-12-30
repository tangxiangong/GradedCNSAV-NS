import CNSAV.TrialComparison

/-! The experimental grid satisfies both original left-endpoint inequalities with uniform constants. -/

namespace CNSAV.Experiment
open Set Filter Paper Paper.Partition
open scoped Topology
variable {p τ α d t x y G : ℝ} {i j m n : ℕ}

/-- Matching exponents for the first step and the remaining
power differences. -/
theorem startup_power (hτ : 0 < τ) (hp : p=1/(1-α)) (hi : α < 1) :
    (τ^p)^α*τ=τ^p ∧ p*α=p-1 := by
  have he : p*α=p-1 := by linarith only [(eq_div_iff (sub_pos.mpr hi).ne').mp hp]
  rw [← Real.rpow_mul hτ.le,← Real.rpow_add_one hτ.ne',he,sub_add_cancel]
  exact ⟨rfl,rfl⟩

/-- Raising both sides of a comparison to the grading exponent
does not increase a coefficient at least one. -/
theorem graded_power (hG : 1 ≤ G) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : α ∈ Icc (0:ℝ) 1) (h : x ≤ G*y) : x^α ≤ G*y^α := by
  have ht := Real.rpow_le_rpow hx h ha.1
  rw [Real.mul_rpow (zero_le_one.trans hG) hy] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le hG ha.2)
    (Real.rpow_nonneg hy α))

namespace Trial
variable (g : Trial p m τ) (lo : (3:ℝ)/4 < α) (hi : α < 1) (hp : p=1/(1-α))
include g lo hi hp

/-- Both sides of the grading law for an arbitrary step with
a positive left endpoint, including the second Euler step. -/
theorem law (i : ℕ) (hi₀ : 1 ≤ i) :
    let t := time p m τ
    t (i+1)-t i ≤ factor p^3*(t i)^α*τ ∧
    (t i)^α*τ ≤ factor p^3*(t (i+1)-t i) := by
  intro t
  have ht := g.root.1
  have h := (factor_bounds g.power).1
  have hq := zero_lt_one.trans_le h
  have hα : α ∈ Icc (0:ℝ) 1 := ⟨by linarith,hi.le⟩
  obtain ⟨hst,he⟩ := startup_power ht hp hi
  match i with
  | 0 => omega
  | 1 =>
    have h₂ : t 2-t 1=τ^p := by change time p m τ 2-time p m τ 1=_; rw [time_two,time]; ring
    change t 2-t 1 ≤ factor p^3*(τ^p)^α*τ ∧ (τ^p)^α*τ ≤ factor p^3*(t 2-t 1)
    rw [h₂,mul_assoc,hst]
    have hb := le_mul_of_one_le_left (Real.rpow_nonneg ht.le p) (one_le_pow₀ (n := 3) h)
    exact ⟨hb,hb⟩
  | i+2 =>
    have ha := zero_lt_one.trans_le (abscissa_one g.power i)
    have ht₀ : 0 ≤ time p m τ (i+2) :=
      ((show time p m τ 0=0 from rfl).symm.le.trans
        (monotone_nat_of_le_succ (fun j => (g.increasing j).le) (Nat.zero_le _)))
    have hn : 0 ≤ nodeScale p τ i := by unfold nodeScale; positivity
    have hm : (nodeScale p τ i)^α*τ=stepScale p τ i := by
      rw [nodeScale,Real.mul_rpow (by positivity) (by positivity),mul_right_comm,hst,
        ← Real.rpow_mul ha.le,he,stepScale]
    have h₁ := mul_le_mul_of_nonneg_right (graded_power h hn ht₀ hα (g.nodes i).2) ht.le
    have h₂ := mul_le_mul_of_nonneg_right (graded_power h ht₀ hn hα (g.nodes i).1) ht.le
    rw [hm] at h₁
    rw [mul_assoc,hm] at h₂
    constructor
    · exact (g.steps i).1.trans ((mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)).trans_eq
        (by unfold t; ring))
    · exact h₂.trans ((mul_le_mul_of_nonneg_left (g.steps i).2 hq.le).trans_eq
        (by unfold t; ring))

/-- A genuine partition of [0,1], with m+3 steps, the maximum
computed from the nodes and the original power of that maximum. -/
theorem partition :
    Partition (m+1) (time p m τ) (meshStep (m+1) (time p m τ)) α (factor p^3) 1 := by
  rw [g.maximum]
  refine ⟨by omega,rfl,g.final,fun i _ => g.increasing i,lo,hi,
    one_le_pow₀ (factor_bounds g.power).1,fun _ h => g.step_le h,?_,?_,?_⟩
  · rw [time,← hp]
  · intro i hi₀ _
    rw [div_one]
    exact (g.law lo hi hp i hi₀).1
  · intro i hi₀ _
    rw [div_one]
    exact (g.law lo hi hp i hi₀).2

end Trial

end CNSAV.Experiment
