import CNSAV.GeneratedNodes
import CNSAV.ShortSwitch
import CNSAV.ReportedSwitch
import CNSAV.ScheduleCost

/-! Realization of all trial time grids as schedules of the convergence theorem, with no normalization or cutoff left to choose. -/

namespace CNSAV.Experiment
open Set Filter Paper Paper.Partition
open scoped Topology
variable {p τ α d t x y G : ℝ} {i j m n : ℕ}

/-- Admissible auxiliary power corresponding to the original exponent. -/
structure Exponent (p α : ℝ) : Prop where
  /-- Strict lower threshold from the singular error sum. -/
  lo : (3:ℝ)/4 < α
  /-- Integrable grading weight. -/
  hi : α < 1
  /-- Power in the normalized affine progression. -/
  power : p=1/(1-α)

namespace Exponent
variable (a : Exponent p α)

include a in
/-- The admissible power exceeds four. -/
theorem above : 4 < p := a.power.symm ▸ power_gt_four a.lo a.hi

/-- Unique normalization scalar for m+3 intervals. -/
noncomputable def root (m : ℕ) := (trial_unique a.above m).exists.choose

/-- The selected root realizes all the scalar constraints. -/
theorem trial (m : ℕ) : Trial p m (a.root m) := (trial_unique a.above m).exists.choose_spec

/-- The actual nodes from the scalar root and both equal starts. -/
noncomputable def schedule (m : ℕ) : Schedule 1 α (factor p^3) :=
  ⟨m+1,time p m (a.root m),(a.trial m).partition a.lo a.hi a.power⟩

/-- The normalized parameter is the actual maximum step. -/
theorem size (m : ℕ) : (a.schedule m).size=a.root m := (a.trial m).maximum

/-- The time schedules refine independently of any spatial subdivision. -/
theorem small : Tendsto (fun m => (a.schedule m).size) atTop (𝓝 0) := by
  simp_rw [a.size]
  exact trial_limit a.trial

/-- The exact root is the limit of bisection and the actual grid is
the cumulative point array obtained using the logarithmic formulas. -/
theorem generation (m : ℕ) :
    Tendsto (estimate p m) atTop (𝓝 (a.schedule m).size) ∧
    (∀ i, ∀ h : i < (nodes p m (a.root m)).length,
      (nodes p m (a.root m))[i]=(a.schedule m).t i) ∧
    (nodes p m (a.root m))[m+3]'(by rw [nodes_length]; omega)=1 ∧
    2*(a.root m)^p+(a.root m)*logSum p m=1 ∧
    (∀ n, |estimate p m n-a.root m| ≤ (1/2:ℝ)^n) ∧
    (∀ n, generationWork p (a.root m) m n ≤ (n+2)*(m+3)) ∧
    ∀ i : ℕ, 1 ≤ i → ((i:ℝ)/(m+3))^p ≤ p^p*factor p*(a.schedule m).t i ∧
      (a.schedule m).t i ≤ (3*p)^p*factor p*((i:ℝ)/(m+3))^p := by
  have b := a.trial m
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := b.generated
  rw [a.size]
  exact ⟨b.root_limit,h₁,h₂,h₃,h₄,h₅,b.node_order⟩

/-- Oseen solve count for the specified cutoff, on the normalized grid. -/
noncomputable def predicted (m : ℕ) (d : ℝ) := (a.schedule m).oseenCount d

/-- Agreement of the counted Oseen solves and the analytical crossing. -/
theorem predicted_eq (m : ℕ) (hd : d < 1) :
    a.predicted m d=lastOseen p m (a.root m) d := ((a.schedule m).work hd).oseen

/-- The asymptotic fraction uses the computed cutoff for each mesh. -/
theorem fraction (hd : d ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun m => (a.predicted m d : ℝ)/((a.schedule m).N+2:ℝ)) atTop (𝓝 (d^(1/p))) := by
  have he (m) : ((a.schedule m).N:ℝ)+2=(m:ℝ)+3 := by
    change ((m+1:ℕ):ℝ)+2=_
    push_cast
    ring
  simp_rw [he,fun m => a.predicted_eq m hd.2]
  exact cutoff_limit a.trial a.lo a.hi a.power hd

end Exponent

/-- Power five and the corresponding exponent 0.8. -/
theorem five : Exponent 5 (4/5) := ⟨by norm_num,by norm_num,by norm_num⟩

/-- Power 25/6 and exponent 0.76. -/
theorem fractionalPower : Exponent (25/6) (19/25) := ⟨by norm_num,by norm_num,by norm_num⟩

/-- The five reported solve counts on concrete grids and the precise
number of remaining double-extrapolated steps in the shortest layer. -/
theorem prediction_counts :
    five.predicted 253 (1/32)=126 ∧ fractionalPower.predicted 253 (1/32)=110 ∧
    (1:ℝ)/2^20 < (five.schedule 61).t 1 ∧ five.predicted 61 (1/2^20)=2 ∧
    five.predicted 125 (1/2^20)=5 ∧ five.predicted 253 (1/2^20)=13 ∧
    256-five.predicted 253 (1/2^20)=243 := by
  rw [five.predicted_eq 253 (by norm_num : (1:ℝ)/32 < 1),
    fractionalPower.predicted_eq 253 (by norm_num : (1:ℝ)/32 < 1),
    five.predicted_eq 61 (by norm_num : (1:ℝ)/2^20 < 1),
    five.predicted_eq 125 (by norm_num : (1:ℝ)/2^20 < 1),
    five.predicted_eq 253 (by norm_num : (1:ℝ)/2^20 < 1)]
  have h := short_64 (five.trial 61)
  exact ⟨reported_five (five.trial 253),reported_fraction (fractionalPower.trial 253),
    h.1,h.2,short_128 (five.trial 125),short_256 (five.trial 253)⟩

end CNSAV.Experiment
