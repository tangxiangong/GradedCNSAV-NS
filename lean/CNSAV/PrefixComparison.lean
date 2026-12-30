import CNSAV.PowerIncrement
import Mathlib.Analysis.SpecialFunctions.Exp

/-! A comparison for the singular coefficients in the mass and gradient
error estimates. Index zero here denotes the first positive time of the
chosen interval. The accumulated consistency error need only admit a
power bound on every prefix. -/
namespace CNSAV.Paper
open scoped BigOperators

private theorem absorb_exponential {x A Z : ℝ} (hx : 0 ≤ x) (hs : 2*x ≤ 1)
    (hA : 0 ≤ A) (h : Z ≤ A+x*Z) : Z ≤ A*Real.exp (2*x) := by
  have hp : 0 < 1-x := by linarith only [hs]
  have hex : 1 ≤ (1-x)*Real.exp (2*x) := by
    have h₁ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*x)) hp.le
    linarith only [h₁,mul_nonneg hx (show 0 ≤ 1-2*x by linarith only [hs])]
  apply le_of_mul_le_mul_left _ hp
  linarith only [h,mul_le_mul_of_nonneg_left hex hA]

private theorem history_sum_bound (current : Bool) (t P : ℕ → ℝ) {N : ℕ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ht : 0 ≤ t 0)
    (inc : ∀ i < N, t i ≤ t (i+1))
    (small : current = true → ∀ i < N, 4*B*(t (i+1)-t i) ≤ 1)
    (ineq : ∀ n ≤ N, P n ≤ 2*A+
      ∑ j ∈ Finset.range n, 2*B*(t (j+1)-t j)*P (if current then j+1 else j)) :
    P N ≤ 2*A*Real.exp ((if current then 4*B else 2*B)*t N) := by
  let R := fun n => 2*A+
    ∑ j ∈ Finset.range n, 2*B*(t (j+1)-t j)*P (if current then j+1 else j)
  let c := if current then 4*B else 2*B
  have hc : 0 ≤ c := by unfold c; split <;> positivity
  have bound (n : ℕ) (hn : n ≤ N) : R n ≤ 2*A*Real.exp (c*t n) := by
    induction n with
    | zero =>
      simp only [R,Finset.range_zero,Finset.sum_empty,add_zero]
      exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr (by positivity))
    | succ n ih =>
      let x := 2*B*(t (n+1)-t n)
      have hx : 0 ≤ x := mul_nonneg (by positivity) (sub_nonneg.mpr (inc n hn))
      have he : R (n+1)=R n+x*P (if current then n+1 else n) := by
        unfold R x
        rw [Finset.sum_range_succ,add_assoc]
      have hu : R n ≤ 2*A*Real.exp (c*t n) := ih (by omega)
      have eq : 2*A*Real.exp (c*t (n+1))=2*A*Real.exp (c*t n)*Real.exp (c*(t (n+1)-t n)) := by
        rw [mul_assoc (2*A),← Real.exp_add]
        ring_nf
      rw [eq]
      cases h : current
      · simp only [h,Bool.false_eq_true,↓reduceIte] at he
        have hp : P n ≤ R n := ineq _ (by omega)
        rw [he]
        have hz : c*(t (n+1)-t n)=x := by simp [x,c,h]
        rw [hz]
        refine (add_le_add hu (mul_le_mul_of_nonneg_left (hp.trans hu) hx)).trans ?_
        rw [mul_comm x,← mul_one_add,add_comm (1:ℝ)]
        exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity)
      · simp only [h,↓reduceIte] at he
        have hp : P (n+1) ≤ R (n+1) := ineq _ hn
        have hs : 2*x ≤ 1 := by unfold x; linarith only [small h n hn]
        have hz : c*(t (n+1)-t n)=2*x := by simp [x,c,h]; ring
        rw [hz]
        exact absorb_exponential hx hs (by positivity)
          (he.le.trans (add_le_add hu (mul_le_mul_of_nonneg_left hp hx)))
  exact (ineq N le_rfl).trans (bound N le_rfl)

/-- Singular comparison on a positive part of the partition. The
current-node case permits implicit histories and requires the bounded
coefficient step condition. For strictly earlier histories this
condition is absent and the exponential rate is halved. The allowance
at the first node accounts for the lower endpoint in the power sum. -/
theorem prefix_comparison (current : Bool) (t z Y : ℕ → ℝ) {N : ℕ} {μ A B : ℝ}
    (hμ : 0 < μ) (h₁ : μ ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ht : ∀ i ≤ N, 0 < t i) (mono : ∀ i n, i ≤ n → n ≤ N → t i ≤ t n)
    (hz : ∀ i ≤ N, 0 ≤ z i)
    (hist : ∀ j < N, ∃ l ≤ (if current then j+1 else j), Y (j+1) ≤ z l)
    (small : current = true → ∀ i < N, 4*B*(t (i+1)-t i) ≤ 1)
    (ineq : ∀ n ≤ N, z n ≤ A*((t n)^μ+(t 0)^μ)+
      ∑ j ∈ Finset.range n, (t (j+1)-t j)*(μ/(2*t (j+1))+B)*Y (j+1)) :
    z N ≤ 2*A*(t N)^μ*Real.exp ((if current then 4*B else 2*B)*t N) := by
  let val := fun i => z i/(t i)^μ
  have ne (n : ℕ) : (Finset.range (n+1)).Nonempty := ⟨0,Finset.mem_range.mpr (by omega)⟩
  let P := fun n => (Finset.range (n+1)).sup' (ne n) val
  have pow (n : ℕ) (hn : n ≤ N) : 0 < (t n)^μ := Real.rpow_pos_of_pos (ht n hn) _
  have inc (i : ℕ) (hi : i < N) := mono i (i+1) (Nat.le_succ i) hi
  have leP (i n : ℕ) (h : i ≤ n) : val i ≤ P n :=
    Finset.le_sup' val (Finset.mem_range.mpr (show i < n+1 by omega))
  have pos (n : ℕ) (hn : n ≤ N) : 0 ≤ P n :=
    (div_nonneg (hz n hn) (pow n hn).le).trans (leP n n le_rfl)
  let last (j : ℕ) := if current then j+1 else j
  have le (j : ℕ) : last j ≤ j+1 := by unfold last; split <;> omega
  have y_bound (j n : ℕ) (hj : j < N) (hi : last j ≤ n) (hn : n ≤ N) :
      Y (j+1) ≤ P n*(t (j+1))^μ := by
    obtain ⟨l,hl,hy⟩ := hist j hj
    have h := (div_le_iff₀ (pow l (hl.trans (hi.trans hn)))).mp (leP l n (hl.trans hi))
    have hm := Real.rpow_le_rpow (ht l (hl.trans (hi.trans hn))).le (mono _ _ (hl.trans (le j)) hj) hμ.le
    exact hy.trans (h.trans (mul_le_mul_of_nonneg_left hm (pos n hn)))
  let cost := fun j => 2*B*(t (j+1)-t j)*P (last j)
  have cost_nonneg (j : ℕ) (hl : j < N) : 0 ≤ cost j :=
    mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr (inc j hl))) (pos _ ((le j).trans hl))
  have terms (i n j : ℕ) (hi : i ≤ n) (hn : n ≤ N) (hj : j < i) :
      (t (j+1)-t j)*(μ/(2*t (j+1))+B)*Y (j+1) ≤
        P n/2*((t (j+1))^μ-(t j)^μ)+cost j*((t i)^μ/2) := by
    have hl := hj.trans_le (hi.trans hn)
    have hk := sub_nonneg.mpr (inc j hl)
    have hp := ht (j+1) hl
    have hg := (le_div_iff₀ hμ).mp (graded_power_increment (ht j hl.le).le hp hμ h₁)
    rw [Real.rpow_sub_one hp.ne'] at hg
    have hh := mul_le_mul_of_nonneg_left hg (pos n hn)
    have ha := mul_le_mul_of_nonneg_left (y_bound j n hl ((le j).trans (hj.trans_le hi)) hn)
      (show 0 ≤ (t (j+1)-t j)*(μ/(2*t (j+1))) by positivity)
    have ht' := Real.rpow_le_rpow hp.le (mono _ _ hj (hi.trans hn)) hμ.le
    have hb := mul_le_mul_of_nonneg_left ((y_bound j (last j) hl le_rfl ((le j).trans hl)).trans
      (mul_le_mul_of_nonneg_left ht' (pos _ ((le j).trans hl)))) (mul_nonneg hk hB)
    unfold cost
    rw [show μ/(2*t (j+1))=μ/2*(t (j+1))⁻¹ by ring] at ha ⊢
    rw [div_eq_mul_inv ((t (j+1))^μ)] at hh
    linarith only [ha,hh,hb]
  have recurrence (n : ℕ) (hn : n ≤ N) : P n ≤ 2*A+∑ j ∈ Finset.range n, cost j := by
    obtain ⟨i,mem,eq⟩ := Finset.exists_mem_eq_sup' (ne n) val
    have hi : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp mem)
    have eq' : P n*(t i)^μ=z i := (eq_div_iff (pow i (by omega)).ne').mp eq
    have hsum := Finset.sum_le_sum (s := Finset.range i)
      (fun j hj => terms i n j hi hn (Finset.mem_range.mp hj))
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_range_sub (fun j => (t j)^μ),
      ← Finset.sum_mul] at hsum
    have hsub : ∑ j ∈ Finset.range i, cost j ≤ ∑ j ∈ Finset.range n, cost j := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi) ?_
      intro j hj _
      have hl := (Finset.mem_range.mp hj).trans_le hn
      exact cost_nonneg j hl
    rcases le_total (P n) (2*A) with hP|hP
    · exact hP.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun j hj =>
        cost_nonneg j ((Finset.mem_range.mp hj).trans_le hn)))
    apply le_of_mul_le_mul_right _ (pow i (by omega))
    linarith only [eq',hsum,ineq i (by omega),mul_le_mul_of_nonneg_right hP (pow 0 (by omega)).le,
      mul_le_mul_of_nonneg_right hsub (pow i (by omega)).le]
  have hmax := history_sum_bound current t P hA hB (ht 0 (by omega)).le inc small recurrence
  have h := (div_le_iff₀ (pow N le_rfl)).mp ((leP N N le_rfl).trans hmax)
  exact h.trans_eq (by ring)

end CNSAV.Paper
