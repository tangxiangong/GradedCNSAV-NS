import CNSAV.PaperData

/-! From the left-endpoint mesh law to the estimates used by the time
analysis. The number of intervals in the paper is N+2 here. The constants
can depend on the grading exponent and on the final time. -/
namespace CNSAV.Paper
open scoped BigOperators

/-- Raw mesh hypotheses. The factor T⁻ᵅ has been absorbed into G.
The first power law allows the two-sided equivalence in the text. -/
structure Grading (N : ℕ) (t : ℕ → ℝ) (τ α G : ℝ) : Prop where
  zero : t 0 = 0
  inc : ∀ n < N+2, t n < t (n+1)
  lo : (3:ℝ)/4 < α
  hi : α < 1
  one : 1 ≤ G
  maxStep : ∀ n < N+2, t (n+1)-t n ≤ τ
  startUpper : (t 1)^(1-α) ≤ G*τ
  startLower : τ ≤ G*(t 1)^(1-α)
  upper : ∀ n, 1 ≤ n → n < N+2 → t (n+1)-t n ≤ G*τ*(t n)^α
  lower : ∀ n, 1 ≤ n → n < N+2 → τ*(t n)^α ≤ G*(t (n+1)-t n)

namespace Grading
variable {N : ℕ} {t : ℕ → ℝ} {τ α G : ℝ}

/-- The prescribed first step gives the exact normalization at node one. -/
theorem first_power (hτ : 0 < τ) (hα : α < 1) :
    (τ^((1:ℝ)/(1-α)))^(1-α)=τ := by
  rw [← Real.rpow_mul hτ.le,div_mul_cancel₀ _ (sub_pos.mpr hα).ne',Real.rpow_one]

/-- Increment bound independent of the number of intervals. -/
noncomputable def ratio (G : ℝ) := 1+G^2

/-- Constant for the two right-endpoint comparisons. -/
noncomputable def factor (G α : ℝ) := G*(ratio G)^α

variable (g : Grading N t τ α G)
include g

theorem time_pos {i : ℕ} (hi : 1 ≤ i) (top : i ≤ N+2) : 0 < t i := by
  have h := g.inc 0 (by omega)
  rw [g.zero] at h
  exact h.trans_le (nodes_mono g.inc hi top)

theorem tau_pos : 0 < τ := (sub_pos.mpr (g.inc 0 (by omega))).trans_le (g.maxStep 0 (by omega))

theorem adjacent {i : ℕ} (lo : 1 ≤ i) (hi : i < N+2) :
    t (i+1) ≤ ratio G*t i := by
  have hα := g.hi
  have hG := g.one
  have hp := g.time_pos lo hi.le
  have h₁ := g.time_pos (by omega : 1 ≤ 1) (by omega)
  have hpow := Real.rpow_le_rpow h₁.le (nodes_mono g.inc lo hi.le) (sub_nonneg.mpr hα.le)
  have hτ := g.startLower.trans (mul_le_mul_of_nonneg_left hpow (by linarith))
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ (show 0 ≤ G by linarith))
    (Real.rpow_nonneg hp.le α)
  rw [show G*(G*(t i)^(1-α))*(t i)^α=G^2*t i by
    rw [mul_assoc G (G*_ : ℝ),mul_assoc G,← Real.rpow_add hp,sub_add_cancel,Real.rpow_one]
    ring] at h
  unfold ratio
  linarith only [g.upper _ lo hi,h]

theorem factor_ge : G ≤ factor G α := by
  have hG := g.one
  have hα : 0 ≤ α := by linarith [g.lo]
  exact le_mul_of_one_le_right (by linarith) (Real.one_le_rpow (by unfold ratio; exact le_add_of_nonneg_right (sq_nonneg _)) hα)

theorem node_pair (j : ℕ) (hj : j < N) :
    t (j+3) ≤ (ratio G)^2*t (j+2) ∧ t (j+3) ≤ (ratio G)^2*t (j+1) := by
  have h₀ : 0 ≤ ratio G := by unfold ratio; positivity
  have h := (g.adjacent (by omega : 1 ≤ j+2) (by omega)).trans
    (mul_le_mul_of_nonneg_left (g.adjacent (by omega : 1 ≤ j+1) (by omega)) h₀)
  rw [← mul_assoc,← sq] at h
  exact ⟨h.trans (mul_le_mul_of_nonneg_left (g.inc (j+1) (by omega)).le (sq_nonneg _)),h⟩

theorem right_node {i : ℕ} (hi : i < N+2) :
    k t (i+1) ≤ factor G α*τ*(t (i+1))^α ∧
    τ*(t (i+1))^α ≤ factor G α*k t (i+1) := by
  have hG := zero_lt_one.trans_le g.one
  have hτ := g.tau_pos
  have hα : 0 ≤ α := by linarith [g.lo]
  have hstep := sub_pos.mpr (g.inc i hi)
  have pos := g.time_pos (Nat.succ_pos i) hi
  simp only [k,Nat.add_sub_cancel]
  cases i with
  | zero =>
    rw [g.zero,sub_zero]
    have eq : (t 1)^(1-α)*(t 1)^α=t 1 := by
      rw [← Real.rpow_add pos,sub_add_cancel,Real.rpow_one]
    constructor
    · exact eq.ge.trans (mul_le_mul_of_nonneg_right
        (g.startUpper.trans (mul_le_mul_of_nonneg_right g.factor_ge hτ.le))
        (Real.rpow_nonneg pos.le _))
    · have h := mul_le_mul_of_nonneg_right g.startLower (Real.rpow_nonneg pos.le α)
      rw [mul_assoc,eq] at h
      exact h.trans (mul_le_mul_of_nonneg_right g.factor_ge pos.le)
  | succ n =>
    have hn := Nat.succ_pos n
    have hs := g.time_pos hn hi.le
    constructor
    · exact (g.upper _ hn hi).trans (mul_le_mul
        (mul_le_mul_of_nonneg_right g.factor_ge hτ.le)
        (Real.rpow_le_rpow hs.le (g.inc (n+1) hi).le hα) (Real.rpow_nonneg hs.le _)
        (mul_nonneg (hG.le.trans g.factor_ge) hτ.le))
    · have hr : 0 ≤ ratio G := by unfold ratio; positivity
      have h := Real.rpow_le_rpow pos.le (g.adjacent hn hi) hα
      rw [Real.mul_rpow hr hs.le] at h
      have hh := mul_le_mul_of_nonneg_left (g.lower _ hn hi) (Real.rpow_nonneg hr α)
      unfold factor
      linarith only [mul_le_mul_of_nonneg_left h hτ.le,hh]
/-- Any two earlier positive indices within the stated comparison have
comparable steps, even if the sequence of step lengths oscillates. -/
theorem step_pair {i n : ℕ} (hi : i < N+2) (hn : n < N+2)
    (bound : t (i+1) ≤ (ratio G)^2*t (n+1)) :
    k t (i+1) ≤ ((factor G α)^2*((ratio G)^2)^α)*k t (n+1) := by
  have ha := g.time_pos (Nat.succ_pos i) hi
  have hb := g.time_pos (Nat.succ_pos n) hn
  have hα : 0 ≤ α := by linarith [g.lo]
  have ht := g.tau_pos
  have hF := (zero_lt_one.trans_le g.one).trans_le g.factor_ge
  have h := Real.rpow_le_rpow ha.le bound hα
  rw [Real.mul_rpow (sq_nonneg _) hb.le] at h
  apply (g.right_node hi).1.trans
  apply (mul_le_mul_of_nonneg_left h (show 0 ≤ factor G α*τ by positivity)).trans
  have h₁ := mul_le_mul_of_nonneg_left (g.right_node hn).2
    (show 0 ≤ factor G α*((ratio G)^2)^α by positivity)
  linarith only [h₁]

theorem start_bound (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ 2) :
    (t i)^(1-α) ≤ ((ratio G)^(1-α)*G)*τ := by
  have hG : 0 ≤ ratio G := by unfold ratio; positivity
  have h := (nodes_mono g.inc hi (by omega)).trans (g.adjacent (by omega : 1 ≤ 1) (by omega))
  have hp := g.time_pos lo (by omega)
  have h₁ := g.time_pos (by omega : 1 ≤ 1) (by omega)
  apply (Real.rpow_le_rpow hp.le h (sub_nonneg.mpr g.hi.le)).trans
  rw [Real.mul_rpow hG h₁.le,mul_assoc]
  exact mul_le_mul_of_nonneg_left g.startUpper (by positivity)

/-- All mesh inputs to the velocity and scalar theorems constructed
solely from the original grading. -/
noncomputable def grid : Grid N t τ α where
  grade := factor G α
  startGrade := (ratio G)^(1-α)*G
  stepRatio := (factor G α)^2*((ratio G)^2)^α
  nodeRatio := (ratio G)^2
  tau_pos := g.tau_pos
  alphaLower := g.lo
  alphaUpper := g.hi
  stepRatio_pos := by
    have h : 1 ≤ ratio G := le_add_of_nonneg_right (sq_nonneg _)
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (g.one.trans g.factor_ge))
      (Real.one_le_rpow (one_le_pow₀ h) (by linarith [g.lo]))
  nodeRatio_pos := one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg _))
  grade_pos := (zero_lt_one.trans_le g.one).trans_le g.factor_ge
  maxStep := fun i hi => by simpa [k] using g.maxStep i hi
  upper := fun _ hi => (g.right_node hi).1
  lower := fun _ hi => (g.right_node hi).2
  startupGrade := g.start_bound
  adjacentNodes := g.node_pair
  adjacentSteps := fun j hj =>
    ⟨g.step_pair (by omega : j+2 < N+2) (by omega : j+1 < N+2) (g.node_pair j hj).1,
     g.step_pair (by omega : j+2 < N+2) (by omega : j < N+2) (g.node_pair j hj).2⟩

/-- Upper and lower bounds on work, using only the concave power
increment. The first interval is included without sampling a singular
integrand at zero. -/
theorem count :
    t (N+2) ≤ ((N+2 : ℕ) : ℝ)*τ ∧
    ((N+2 : ℕ) : ℝ)*τ ≤ factor G α*(t (N+2))^(1-α)/(1-α) := by
  have low := Finset.sum_le_sum (s := Finset.range (N+2))
    (fun n hn => g.maxStep n (Finset.mem_range.mp hn))
  rw [Finset.sum_range_sub, g.zero,sub_zero,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at low
  refine ⟨low,?_⟩
  have hα := sub_pos.mpr g.hi
  have hf := (zero_lt_one.trans_le g.one).trans_le g.factor_ge
  have step (n : ℕ) (hn : n < N+2) :
      τ ≤ (factor G α/(1-α))*((t (n+1))^(1-α)-(t n)^(1-α)) := by
    have ht := g.time_pos (Nat.succ_pos n) hn
    have hs : 0 ≤ t n := by
      simpa only [g.zero] using nodes_mono g.inc (Nat.zero_le n) hn.le
    have hp := graded_power_increment hs ht hα (by linarith only [g.lo])
    rw [show 1-α-1= -α by ring,Real.rpow_neg ht.le] at hp
    have h := (g.right_node hn).2
    simp only [k,Nat.add_sub_cancel] at h
    have h₁ := (le_div_iff₀ (Real.rpow_pos_of_pos ht α)).mpr h
    rw [div_eq_mul_inv] at h₁
    rw [div_eq_mul_inv] at hp ⊢
    linarith only [h₁,mul_le_mul_of_nonneg_left hp hf.le]
  have total := Finset.sum_le_sum (s := Finset.range (N+2))
    (fun i hi => step i (Finset.mem_range.mp hi))
  rw [← Finset.mul_sum,Finset.sum_range_sub (fun i => (t i)^(1-α)),g.zero,
    Real.zero_rpow hα.ne',sub_zero,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at total
  exact total.trans_eq (by ring)

end Grading
end CNSAV.Paper
namespace CNSAV.Paper
open Finset

/-- Raw grading in the normalization of equation (3.1). The equivalence
constant A is fixed for the entire family. -/
structure Partition (N : ℕ) (t : ℕ → ℝ) (τ α A T : ℝ) : Prop where
  regular : 0 < N
  zero : t 0=0
  final : t (N+2)=T
  inc : ∀ n < N+2, t n < t (n+1)
  lo : (3:ℝ)/4 < α
  hi : α < 1
  one : 1 ≤ A
  maxStep : ∀ n < N+2, t (n+1)-t n ≤ τ
  first : t 1=τ^((1:ℝ)/(1-α))
  upper : ∀ n, 1 ≤ n → n < N+2 → t (n+1)-t n ≤ A*(t n/T)^α*τ
  lower : ∀ n, 1 ≤ n → n < N+2 → (t n/T)^α*τ ≤ A*(t (n+1)-t n)

namespace Partition
variable {N : ℕ} {t : ℕ → ℝ} {τ α A T : ℝ}

/-- Absorb the fixed final time into the two comparison constants. -/
noncomputable def normalize (A T α : ℝ) := max 1 (max (A/T^α) (A*T^α))

/-- Every partition specified in the paper supplies the grading
hypotheses with constants independent of the mesh and N. -/
theorem grading (p : Partition N t τ α A T) : Grading N t τ α (normalize A T α) := by
  have ht := p.inc 0 (by omega)
  rw [p.zero] at ht
  have hp : 0 < T := by rw [← p.final]; exact ht.trans_le (nodes_mono p.inc (by omega) le_rfl)
  have hτ := (sub_pos.mpr (p.inc 0 (by omega))).trans_le (p.maxStep 0 (by omega))
  have one : 1 ≤ normalize A T α := le_max_left _ _
  have he : (t 1)^(1-α)=τ := by rw [p.first,Grading.first_power hτ p.hi]
  have step (n : ℕ) (hn : 1 ≤ n) (h : n < N+2) :
      (t n/T)^α*τ=τ*(t n)^α/T^α := by
    have hs := ht.trans_le (nodes_mono p.inc hn h.le)
    rw [Real.div_rpow hs.le hp.le]
    ring
  refine ⟨p.zero,p.inc,p.lo,p.hi,one,p.maxStep,?_,?_,?_,?_⟩
  · rw [he]; exact le_mul_of_one_le_left hτ.le one
  · rw [he]; exact le_mul_of_one_le_left hτ.le one
  · intro n hn h
    have hu := p.upper n hn h
    rw [mul_assoc,step n hn h] at hu
    have hh : A/T^α ≤ normalize A T α := (le_max_left _ _).trans (le_max_right _ _)
    have hs := ht.trans_le (nodes_mono p.inc hn h.le)
    rw [div_eq_mul_inv] at hu hh
    linarith only [hu,mul_le_mul_of_nonneg_right hh (show 0 ≤ τ*(t n)^α by positivity)]
  · intro n hn h
    have hl := p.lower n hn h
    rw [step n hn h,div_le_iff₀ (Real.rpow_pos_of_pos hp _)] at hl
    have hh : A*T^α ≤ normalize A T α := (le_max_right _ _).trans (le_max_right _ _)
    linarith only [hl,mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr (p.inc n h).le)]

/-- Nodes no later than the prescribed physical cutoff, including both starts. -/
noncomputable def window (N : ℕ) (t : ℕ → ℝ) (b : ℝ) :=
  insert 2 ((range (N+3)).filter (fun i => t i ≤ b))

/-- Last predicted node, even if the physical interval is shorter than step one. -/
noncomputable def cutoff (N : ℕ) (t : ℕ → ℝ) (b : ℝ) : ℕ :=
  (window N t b).max' ⟨2,mem_insert_self _ _⟩

theorem cutoff_bounds (p : Partition N t τ α A T) {b : ℝ} (hb : b < T) :
    2 ≤ cutoff N t b ∧ cutoff N t b ≤ N+2 ∧
    (cutoff N t b=2 ∨ t (cutoff N t b) ≤ b) ∧ b < t (cutoff N t b+1) := by
  have h₂ : 2 ≤ cutoff N t b := le_max' _ _ (mem_insert_self _ _)
  let j := cutoff N t b
  have hj : j ∈ window N t b := max'_mem _ _
  have alt : j=2 ∨ (j < N+3 ∧ t j ≤ b) := by
    simpa only [window,mem_insert,mem_filter,mem_range] using hj
  have top : j ≤ N+2 := by omega
  refine ⟨h₂,top,alt.imp_right And.right,?_⟩
  by_cases h : j=N+2
  · have hv : b < t (j+1) := by
      have hN : t j ≤ b := by
        rcases alt with h₂'|h'
        · have := p.regular; omega
        · exact h'.2
      rw [h,p.final] at hN
      exact False.elim (hb.not_ge hN)
    exact hv
  · by_contra! ht
    have hmem : j+1 ∈ window N t b :=
      mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr (by omega),ht⟩)
    exact Nat.not_succ_le_self j (le_max' _ _ hmem)

end Partition
end CNSAV.Paper
