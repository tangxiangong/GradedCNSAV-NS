import CNSAV.TrialRoot

/-! The real bisection with the same test and endpoint selector as the experimental scalar normalization. -/

namespace CNSAV.Experiment
open Set Filter Paper Paper.Partition
open scoped Topology
variable {p τ α d t x y G : ℝ} {i j m n : ℕ}

/-- One scalar comparison with unit terminal time. Equality keeps
the midpoint as the upper endpoint, as in the solver. -/
noncomputable def halve (p : ℝ) (m : ℕ) (I : ℝ × ℝ) :=
  let c := (I.1+I.2)/2
  if duration p m c < 1 then (c,I.2) else (I.1,c)

/-- Nested brackets starting at zero and one. -/
noncomputable def bracket (p : ℝ) (m : ℕ) : ℕ → ℝ × ℝ
  | 0 => (0,1)
  | n+1 => halve p m (bracket p m n)

/-- Select the endpoint with smaller residual, breaking ties upwards. -/
noncomputable def estimate (p : ℝ) (m n : ℕ) : ℝ :=
  let I := bracket p m n
  if |duration p m I.1-1| < |duration p m I.2-1| then I.1 else I.2

/-- Each exact arithmetic iteration halves the width. -/
theorem width (p : ℝ) (m n : ℕ) :
    (bracket p m n).2-(bracket p m n).1=(1/2:ℝ)^n := by
  induction n with
  | zero => simp [bracket]
  | succ n ih =>
    rw [bracket,pow_succ,← ih]
    unfold halve
    dsimp only
    split <;> dsimp only <;> ring

namespace Trial
variable (g : Trial p m τ)
include g

/-- The exact normalization root remains in each bracket. -/
theorem encloses (n : ℕ) :
    0 ≤ (bracket p m n).1 ∧ τ ∈ Icc (bracket p m n).1 (bracket p m n).2 := by
  induction n with
  | zero => exact ⟨le_rfl,g.root.1.le,g.root.2.le⟩
  | succ n ih =>
    obtain ⟨h,h₁,h₂⟩ := ih
    let c := ((bracket p m n).1+(bracket p m n).2)/2
    have hc : 0 ≤ c := by unfold c; linarith
    have ht := duration_strict g.power m
    rw [bracket]
    unfold halve
    dsimp only
    split
    · rename_i he
      refine ⟨hc,?_,h₂⟩
      exact (ht.lt_iff_lt hc g.root.1.le).mp (he.trans_eq g.total.symm) |>.le
    · rename_i he
      exact ⟨h,h₁,(ht.le_iff_le g.root.1.le hc).mp (g.total.le.trans (not_lt.mp he))⟩

/-- The endpoint estimate has an absolute error at most 2⁻ⁿ
after n comparisons, independent of the requested step count. -/
theorem accuracy (n : ℕ) : |estimate p m n-τ| ≤ (1/2:ℝ)^n := by
  obtain ⟨_,h₁,h₂⟩ := g.encloses n
  rw [← width p m n,abs_le]
  unfold estimate
  dsimp only
  split <;> constructor <;> linarith

/-- The exact-real endpoint search converges to the unique scalar
parameter of the normalized grid. -/
theorem root_limit : Tendsto (estimate p m) atTop (𝓝 τ) := by
  rw [← tendsto_sub_nhds_zero_iff]
  exact squeeze_zero_norm (fun n => (Real.norm_eq_abs _).le.trans (g.accuracy n))
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

end Trial

end CNSAV.Experiment
