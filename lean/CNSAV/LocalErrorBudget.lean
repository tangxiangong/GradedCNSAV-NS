import CNSAV.LocalErrorClosure
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp

namespace CNSAV
open scoped BigOperators

/-- The increment of a concave power bounds the right-endpoint
quadrature of its derivative. The earlier node may be zero. -/
theorem graded_power_increment {s t r : ℝ} (hs : 0 ≤ s)
    (ht : 0 < t) (hr : 0 < r) (hr₁ : r ≤ 1) :
    (t-s)*t^(r-1) ≤ (t^r-s^r)/r := by
  have ratio := div_nonneg hs ht.le
  have arg : -1 ≤ s/t-1 := by linarith only [ratio]
  have h := rpow_one_add_le_one_add_mul_self arg hr.le hr₁
  rw [show 1+(s/t-1) = s/t by ring] at h
  have scaled := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg ht.le r)
  rw [Real.div_rpow hs ht.le,div_mul_cancel₀ _ (Real.rpow_pos_of_pos ht r).ne'] at scaled
  have right : (1+r*(s/t-1))*t^r = t^r-r*((t-s)*t^(r-1)) := by
    rw [Real.rpow_sub_one ht.ne']
    field_simp [ht.ne']
    ring
  rw [right] at scaled
  apply (le_div_iff₀ hr).2
  linarith only [scaled]

/-- Divide the grading inequality by the right node. -/
theorem graded_step_ratio {k t G τ α : ℝ} (ht : 0 < t)
    (grading : k ≤ G*τ*t^α) : k/t ≤ G*τ*t^(α-1) := by
  calc
    _ ≤ (G*τ*t^α)/t := div_le_div_of_nonneg_right grading ht.le
    _ = _ := by rw [mul_div_assoc,Real.rpow_sub_one ht.ne']

/-- Sum residual costs proportional to `k * (k/t)^4` over any
prefix of regular steps. The stronger result retains the earlier node
of the summation as a subtraction. -/
theorem graded_residual_sum (m : ℕ) (t b : ℕ → ℝ) {α τ G R : ℝ}
    (hα : (3:ℝ)/4 < α) (hα₁ : α ≤ 1) (hR : 0 ≤ R)
    (grid : ∀ j < m, 0 ≤ t (j+2) ∧ t (j+2) ≤ t (j+3) ∧ 0 < t (j+3))
    (grading : ∀ j < m, t (j+3)-t (j+2) ≤ G*τ*(t (j+3))^α)
    (cost : ∀ j < m, b j ≤ R*(t (j+3)-t (j+2))*((t (j+3)-t (j+2))/t (j+3))^4) :
    (∑ j ∈ Finset.range m, b j) ≤
      (R*G^4/(4*α-3))*τ^4*((t (m+2))^(4*α-3)-(t 2)^(4*α-3)) := by
  let r := 4*α-3
  let D := R*G^4*τ^4/r
  have hr : 0 < r := by dsimp [r]; linarith only [hα]
  have hr₁ : r ≤ 1 := by dsimp [r]; linarith only [hα₁]
  have each (j : ℕ) (hj : j < m) : b j ≤ D*((t (j+3))^r-(t (j+2))^r) := by
    let T := t (j+3)
    let S := t (j+2)
    let k := T-S
    obtain ⟨hs,hst,ht⟩ := grid j hj
    have hk : 0 ≤ k := sub_nonneg.mpr hst
    have step_rat : k/T ≤ G*τ*T^(α-1) := graded_step_ratio ht (grading j hj)
    have p4 := pow_le_pow_left₀ (div_nonneg hk ht.le) step_rat 4
    have pp : (G*τ*T^(α-1))^4 = G^4*τ^4*T^(r-1) := by
      rw [mul_pow,mul_pow,← Real.rpow_mul_natCast ht.le,
        show (α-1)*(4:ℕ) = r-1 by dsimp [r]; ring]
    rw [pp] at p4
    calc
      _ ≤ R*k*(k/T)^4 := cost j hj
      _ ≤ R*k*(G^4*τ^4*T^(r-1)) :=
        mul_le_mul_of_nonneg_left p4 (mul_nonneg hR hk)
      _ = (R*G^4*τ^4)*(k*T^(r-1)) := by ring
      _ ≤ (R*G^4*τ^4)*((T^r-S^r)/r) :=
        mul_le_mul_of_nonneg_left (graded_power_increment hs ht hr hr₁) (by positivity)
      _ = _ := by dsimp only [D,S,T]; ring
  have tel : (∑ j ∈ Finset.range m, ((t (j+3))^r-(t (j+2))^r)) =
      (t (m+2))^r-(t 2)^r := Finset.sum_range_sub (fun j => (t (j+2))^r) m
  calc
    _ ≤ ∑ j ∈ Finset.range m, D*((t (j+3))^r-(t (j+2))^r) :=
      Finset.sum_le_sum fun j hj => each j (Finset.mem_range.mp hj)
    _ = _ := by rw [← Finset.mul_sum,tel]; dsimp only [D,r]; ring

/-- Concavity controls the singular part of the history coefficient
before summation. A new record of the normalized energy can grow only
by a factor determined by the bounded part b. -/
theorem normalized_increment {s t μ b P H H₁ H₂ R : ℝ}
    (hs : 0 < s) (hst : s < t) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (hb : 0 ≤ b) (hP : 0 ≤ P) (small : 6*b*(t-s) ≤ 1/2)
    (old : H₁ ≤ s^μ*P) (older : H₂ ≤ t^μ*P)
    (source : R ≤ μ/2*(t-s)*t^(μ-1)*P)
    (step : H-H₁ ≤ (t-s)*(μ/6/t+b)*(H+H₁+H₂)+R) :
    H ≤ t^μ*P*Real.exp (12*b*(t-s)) := by
  have ht := hs.trans hst
  have hk := sub_nonneg.mpr hst.le
  have hp := Real.rpow_pos_of_pos ht μ
  have hpos : 0 ≤ t^μ*P := mul_nonneg hp.le hP
  have h₀ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (12*b*(t-s))) hpos
  by_cases h : H ≤ t^μ*P
  · exact h.trans ((le_mul_of_one_le_right hpos (by
      apply Real.one_le_exp_iff.mpr; positivity)).trans le_rfl)
  have new := le_of_not_ge h
  have hprev := old.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hs.le hst.le hμ.le) hP)
  have hsum : H+H₁+H₂ ≤ 3*H := by linarith only [new,hprev,older]
  have hstep := step.trans (add_le_add
    (mul_le_mul_of_nonneg_left hsum (show 0 ≤ (t-s)*(μ/6/t+b) by positivity)) source)
  have hpow := (le_div_iff₀ hμ).mp (graded_power_increment hs.le ht hμ hμ₁)
  have hdec := mul_le_mul_of_nonneg_right hpow hP
  have hratio : μ*(t-s)/t ≤ 1 :=
    (div_le_one ht).mpr (by linarith only [mul_le_mul_of_nonneg_right hμ₁ hk,hs])
  have hgap := mul_le_mul_of_nonneg_right hratio (sub_nonneg.mpr new)
  rw [Real.rpow_sub_one ht.ne'] at hstep hdec
  simp only [div_eq_mul_inv _ t] at hstep hdec hgap
  have h₁ : H-t^μ*P ≤ 6*b*(t-s)*H := by
    linarith only [hstep,hdec,hgap,old]
  have h₂ := mul_le_mul_of_nonneg_right small (sub_nonneg.mpr new)
  linarith only [h₁,h₂,h₀]

/-- The fourth-power local residual fits in a fixed fraction of the
increment of the time weight. -/
theorem graded_source {k t α G τ C D P : ℝ} (hk : 0 ≤ k) (ht : 0 < t)
    (hα : (3:ℝ)/4 ≤ α) (hC : 0 ≤ C)
    (grade : k ≤ G*τ*t^α) (budget : C*G^4 ≤ (4*α-3)/2*D)
    (hP : D*τ^4 ≤ P) :
    C*k*((k/t)^2)^2 ≤ (4*α-3)/2*k*t^(4*α-3-1)*P := by
  have hpow := pow_le_pow_left₀ (div_nonneg hk ht.le) (graded_step_ratio ht grade) 4
  rw [mul_pow,mul_pow,← Real.rpow_mul_natCast ht.le,
    show (α-1)*(4:ℕ)=4*α-3-1 by norm_num; ring] at hpow
  have h₁ := mul_le_mul_of_nonneg_left hpow (mul_nonneg hC hk)
  have h₂ := mul_le_mul_of_nonneg_right budget (show 0 ≤ k*τ^4*t^(4*α-3-1) by positivity)
  have hμ : 0 ≤ 4*α-3 := by linarith only [hα]
  have h₃ := mul_le_mul_of_nonneg_left hP (show 0 ≤ (4*α-3)/2*k*t^(4*α-3-1) by positivity)
  linarith only [h₁,h₂,h₃]

/-- Bound every two-history prefix, including both starting nodes. The
local inequality can be conditional on earlier estimates up to the last
node m. The comparison function depends on no spatial parameter. -/
theorem graded_prefix (H t : ℕ → ℝ) {m : ℕ} {α τ b C D G : ℝ}
    (hα : (3:ℝ)/4 < α) (hα₁ : α ≤ 1) (hb : 0 ≤ b) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (budget : C*G^4 ≤ (4*α-3)/2*D)
    (pos : ∀ i, 1 ≤ i → i ≤ m → 0 < t i)
    (inc : ∀ i < m, t i < t (i+1))
    (start : ∀ i, 1 ≤ i → i ≤ 2 → i ≤ m → H i ≤ D*τ^4*(t i)^(4*α-3))
    (step : ∀ i, 2 ≤ i → i < m →
      let k := t (i+1)-t i
      6*b*k ≤ 1/2 ∧ k ≤ G*τ*(t (i+1))^α ∧
      H (i+1)-H i ≤ k*((4*α-3)/6/t (i+1)+b)*(H (i+1)+H i+H (i-1))+
        C*k*((k/t (i+1))^2)^2) :
    ∀ i, 1 ≤ i → i ≤ m →
      H i ≤ (t i)^(4*α-3)*(D*τ^4*Real.exp (12*b*t i)) := by
  let μ := 4*α-3
  have hμ : 0 < μ := by unfold μ; linarith only [hα]
  have hμ₁ : μ ≤ 1 := by unfold μ; linarith only [hα₁]
  have lower (i : ℕ) (hi : 1 ≤ i) (hm : i ≤ m) :
      D*τ^4 ≤ D*τ^4*Real.exp (12*b*t i) := by
    have ht := pos i hi hm
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr (by positivity))
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi hm
    have ht := pos i hi hm
    by_cases early : i ≤ 2
    · exact (start i hi early hm).trans ((mul_comm _ _).le.trans
        (mul_le_mul_of_nonneg_left (lower i hi hm) (Real.rpow_nonneg ht.le _)))
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    obtain ⟨small,grade,recurrence⟩ := step j (by omega) hm
    have hs := pos j (by omega) (by omega)
    have hst := inc j hm
    have hrt : t (j-1) ≤ t j := by
      simpa only [Nat.sub_add_cancel (by omega : 1 ≤ j)] using (inc (j-1) (by omega)).le
    have old := ih j (by omega) (by omega) (by omega)
    have older := ih (j-1) (by omega) (by omega) (by omega)
    let P := D*τ^4*Real.exp (12*b*t j)
    have h₀ : 0 ≤ P := by unfold P; positivity
    have ht₀ := pos (j-1) (by omega) (by omega)
    have h₂ : H (j-1) ≤ (t (j+1))^μ*P := by
      apply older.trans
      exact mul_le_mul (Real.rpow_le_rpow ht₀.le (hrt.trans hst.le) hμ.le)
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left hrt (by positivity))) (by positivity))
        (by positivity) (by positivity)
    have source := graded_source (sub_nonneg.mpr hst.le) ht hα.le hC grade budget
      (lower j (by omega) (by omega))
    apply (normalized_increment hs hst hμ hμ₁ hb h₀ small old h₂ source recurrence).trans_eq
    rw [show 12*b*t (j+1) = 12*b*t j+12*b*(t (j+1)-t j) by ring,Real.exp_add]
    unfold P μ
    ring

end CNSAV
