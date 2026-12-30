import CNSAV.LogRatios
import CNSAV.TrialBisection
import Mathlib.Data.List.Scan

/-! A linear scan of the logarithmic step formulas, with an explicit count of scalar evaluations and additions. -/

namespace CNSAV.Experiment
open Set Filter Paper Paper.Partition
open scoped Topology
variable {p τ α d t x y G : ℝ} {i j m n : ℕ}

/-- The two identical initial spacings and the mapped list of
regular spacings at the supplied normalization parameter. -/
noncomputable def increments (p : ℝ) (m : ℕ) (τ : ℝ) :=
  τ^p :: τ^p :: (List.range (m+1)).map (fun i => τ*logRatio p m i)

/-- Cumulative time array including the initial zero. -/
noncomputable def nodes (p : ℝ) (m : ℕ) (τ : ℝ) :=
  (increments p m τ).scanl (·+·) 0

/-- Number of nodes, including both endpoints. -/
theorem nodes_length (p τ : ℝ) (m : ℕ) : (nodes p m τ).length=m+4 := by
  simp [nodes,increments]

/-- Every entry of the mapped list is the difference between the
corresponding closed-form times. -/
theorem increment_entry (hp : 4 < p) (hi : i < (increments p m τ).length) :
    (increments p m τ)[i]=time p m τ (i+1)-time p m τ i := by
  match i with
  | 0 => simp [increments,time]
  | 1 => simp [increments,time,abscissa]; ring
  | j+2 =>
    rw [time_step]
    simp only [increments,List.getElem_cons_succ,List.getElem_map,List.getElem_range,
      (log_ratio hp m j).2,stepFactor]
    ring

/-- Prefix accumulation, without recomputing any prefix, agrees
with the analytical grid on all computed indices. -/
theorem node_entry (hp : 4 < p) (hi : i < (nodes p m τ).length) :
    (nodes p m τ)[i]=time p m τ i := by
  induction i with
  | zero => simp [nodes,time]
  | succ i ih =>
    have hk := Nat.lt_of_succ_lt hi
    have h : i < (increments p m τ).length := by
      simpa only [nodes,List.length_scanl,Nat.succ_lt_succ_iff] using hi
    unfold nodes at *
    rw [List.getElem_succ_scanl hi,ih hk,increment_entry hp h]
    ring

/-- Work measured in residual evaluations, regular ratio evaluations
and scan additions. Both endpoints are evaluated for the last choice.
Each residual uses the closed expression for the sum of ratios. -/
noncomputable def generationWork (p τ : ℝ) (m rounds : ℕ) :=
  (rounds+2)+(List.range (m+1)).length+(increments p m τ).length

/-- Linear cost for fixed bisection precision. The bound is in
terms of the actual number m+3 of time intervals. -/
theorem generation_bound (p τ : ℝ) (m rounds : ℕ) :
    generationWork p τ m rounds=rounds+2*(m+3) ∧
      generationWork p τ m rounds ≤ (rounds+2)*(m+3) := by
  simp only [generationWork,List.length_range,increments,List.length_cons,List.length_map]
  rw [Nat.add_mul,Nat.mul_add rounds]
  omega

/-- All exact-real grid properties at the normalization root also
apply to the list of cumulative sums used in the experiments. -/
theorem Trial.generated (g : Trial p m τ) :
    (∀ i, ∀ hi : i < (nodes p m τ).length, (nodes p m τ)[i]=time p m τ i) ∧
    (nodes p m τ)[m+3]'(by rw [nodes_length]; omega)=1 ∧
    2*τ^p+τ*logSum p m=1 ∧
    (∀ n, |estimate p m n-τ| ≤ (1/2:ℝ)^n) ∧
    ∀ rounds, generationWork p τ m rounds ≤ (rounds+2)*(m+3) := by
  refine ⟨fun _ h => node_entry g.power h,?_,?_,g.accuracy,
    fun n => (generation_bound _ _ _ n).2⟩
  · rw [node_entry g.power]
    exact g.final
  · rw [(log_sum g.power m).1]
    exact g.total

end CNSAV.Experiment
