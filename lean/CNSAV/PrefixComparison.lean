import CNSAV.LocalErrorBudget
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

private theorem implicit_sum (t P : ℕ → ℝ) {N : ℕ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ht : 0 ≤ t 0)
    (inc : ∀ i < N, t i ≤ t (i+1)) (small : ∀ i < N, 4*B*(t (i+1)-t i) ≤ 1)
    (ineq : ∀ n ≤ N, P n ≤ 2*A+
      ∑ j ∈ Finset.range n, 2*B*(t (j+1)-t j)*P (j+1)) :
    P N ≤ 2*A*Real.exp (4*B*t N) := by
  let R := fun n => 2*A+∑ j ∈ Finset.range n, 2*B*(t (j+1)-t j)*P (j+1)
  have bound (n : ℕ) (hn : n ≤ N) : R n ≤ 2*A*Real.exp (4*B*t n) := by
    induction n with
    | zero =>
      simp only [R,Finset.range_zero,Finset.sum_empty,add_zero]
      exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr (by positivity))
    | succ n ih =>
      let x := 2*B*(t (n+1)-t n)
      have hx : 0 ≤ x := mul_nonneg (by positivity) (sub_nonneg.mpr (inc n hn))
      have recurrence : R (n+1)=R n+x*P (n+1) := by
        unfold R x
        rw [Finset.sum_range_succ,add_assoc]
      have at_next : P (n+1) ≤ R (n+1) := ineq _ hn
      have rhs : R (n+1) ≤ 2*A*Real.exp (4*B*t n)+x*R (n+1) := by
        rw [recurrence] at at_next ⊢
        exact add_le_add (ih (by omega)) (mul_le_mul_of_nonneg_left at_next hx)
      have hs : 2*x ≤ 1 := by unfold x; linarith only [small n hn]
      apply (absorb_exponential hx hs (by positivity) rhs).trans_eq
      rw [mul_assoc (2*A),← Real.exp_add]
      unfold x
      ring_nf
  exact (ineq N le_rfl).trans (bound N le_rfl)

/-- Singular comparison on a positive part of the partition. The sequence
Y may equal the maximum through the current node, a previous maximum,
or zero for an omitted summand. No mesh-dependent constant occurs. -/
theorem prefix_comparison (t z Y : ℕ → ℝ) {N : ℕ} {μ A B : ℝ}
    (hμ : 0 < μ) (h₁ : μ ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ht : ∀ i ≤ N, 0 < t i) (mono : ∀ i n, i ≤ n → n ≤ N → t i ≤ t n)
    (hz : ∀ i ≤ N, 0 ≤ z i)
    (hist : ∀ i ≤ N, ∃ l ≤ i, Y i ≤ z l)
    (small : ∀ i < N, 4*B*(t (i+1)-t i) ≤ 1)
    (ineq : ∀ n ≤ N, z n ≤ A*(t n)^μ+
      ∑ j ∈ Finset.range n, (t (j+1)-t j)*(μ/(2*t (j+1))+B)*Y (j+1)) :
    z N ≤ 2*A*(t N)^μ*Real.exp (4*B*t N) := by
  let val := fun i => z i/(t i)^μ
  have ne (n : ℕ) : (Finset.range (n+1)).Nonempty := ⟨0,Finset.mem_range.mpr (by omega)⟩
  let P := fun n => (Finset.range (n+1)).sup' (ne n) val
  have pow (n : ℕ) (hn : n ≤ N) : 0 < (t n)^μ := Real.rpow_pos_of_pos (ht n hn) _
  have inc (i : ℕ) (hi : i < N) := mono i (i+1) (Nat.le_succ i) hi
  have leP (i n : ℕ) (h : i ≤ n) : val i ≤ P n :=
    Finset.le_sup' val (Finset.mem_range.mpr (show i < n+1 by omega))
  have pos (n : ℕ) (hn : n ≤ N) : 0 ≤ P n :=
    (div_nonneg (hz n hn) (pow n hn).le).trans (leP n n le_rfl)
  have y_bound (i n : ℕ) (hi : i ≤ n) (hn : n ≤ N) : Y i ≤ P n*(t i)^μ := by
    obtain ⟨l,hl,hy⟩ := hist i (hi.trans hn)
    have h := (div_le_iff₀ (pow l (hl.trans (hi.trans hn)))).mp (leP l n (hl.trans hi))
    have hm := Real.rpow_le_rpow (ht l (by omega)).le (mono _ _ hl (by omega)) hμ.le
    exact hy.trans (h.trans (mul_le_mul_of_nonneg_left hm (pos n hn)))
  let cost := fun j => 2*B*(t (j+1)-t j)*P (j+1)
  have terms (i n j : ℕ) (hi : i ≤ n) (hn : n ≤ N) (hj : j < i) :
      (t (j+1)-t j)*(μ/(2*t (j+1))+B)*Y (j+1) ≤
        P n/2*((t (j+1))^μ-(t j)^μ)+cost j*((t i)^μ/2) := by
    have hl := hj.trans_le (hi.trans hn)
    have hk := sub_nonneg.mpr (inc j hl)
    have hp := ht (j+1) hl
    have hg := (le_div_iff₀ hμ).mp (graded_power_increment (ht j hl.le).le hp hμ h₁)
    rw [Real.rpow_sub_one hp.ne'] at hg
    have hh := mul_le_mul_of_nonneg_left hg (pos n hn)
    have ha := mul_le_mul_of_nonneg_left (y_bound (j+1) n (by omega) hn)
      (show 0 ≤ (t (j+1)-t j)*(μ/(2*t (j+1))) by positivity)
    have ht' := Real.rpow_le_rpow hp.le (mono _ _ hj (hi.trans hn)) hμ.le
    have hb := mul_le_mul_of_nonneg_left ((y_bound _ _ le_rfl hl).trans
      (mul_le_mul_of_nonneg_left ht' (pos _ hl))) (mul_nonneg hk hB)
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
      exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr (inc j hl))) (pos _ hl)
    apply le_of_mul_le_mul_right _ (pow i (by omega))
    linarith only [eq',hsum,ineq i (by omega),mul_nonneg (pos n hn) (pow 0 (by omega)).le,
      mul_le_mul_of_nonneg_right hsub (pow i (by omega)).le]
  have hmax := implicit_sum t P hA hB (ht 0 (by omega)).le inc small recurrence
  have h := (div_le_iff₀ (pow N le_rfl)).mp ((leP N N le_rfl).trans hmax)
  exact h.trans_eq (by ring)

end CNSAV.Paper
