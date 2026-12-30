import CNSAV.HistoryBound

/-! Graded fourth-power residuals and the implicit three-node comparison before the switch. -/

namespace CNSAV
open scoped BigOperators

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
  intro i hi him
  by_cases early : i ≤ 2
  · have ht := pos i hi him
    refine (start i hi early him).trans ?_
    rw [mul_comm (D*τ^4)]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp_iff.mpr (by positivity))) (Real.rpow_nonneg ht.le _)
  obtain ⟨n,rfl⟩ : ∃ n, i=n+2 := ⟨i-2,by omega⟩
  let A := D*τ^4/2
  let F (j : ℕ) := C*(t (j+3)-t (j+2))*(((t (j+3)-t (j+2))/t (j+3))^2)^2
  have hA : 0 ≤ A := by unfold A; positivity
  have h₁ := pos 1 (by omega) (by omega)
  have h₂ := pos 2 (by omega) (by omega)
  have first : H 1 ≤ 2*A*(t 2)^μ := by
    have hm' := Real.rpow_le_rpow h₁.le (inc 1 (by omega)).le hμ.le
    apply (start 1 le_rfl (by omega) (by omega)).trans
    apply (mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ D*τ^4)).trans_eq
    unfold A
    ring
  have each (j : ℕ) (hj : j < n) : F j ≤ A*((t (j+3))^μ-(t (j+2))^μ) := by
    have hs := pos (j+2) (by omega) (by omega)
    have ht := pos (j+3) (by omega) (by omega)
    have hk := sub_nonneg.mpr (inc (j+2) (by omega)).le
    have hg := (step (j+2) (by omega) (by omega)).2.1
    have hf := graded_source hk ht hα.le hC hg budget (le_refl (D*τ^4))
    have hc := (le_div_iff₀ hμ).mp (graded_power_increment hs.le ht hμ hμ₁)
    apply hf.trans
    have hv := mul_le_mul_of_nonneg_right hc hA
    unfold A μ at hv ⊢
    linarith only [hv]
  have sum (l : ℕ) (hl : l ≤ n) :
      H 2+(∑ j ∈ Finset.range l, F j) ≤ A*((t (l+2))^μ+(t 2)^μ) := by
    have h := Finset.sum_le_sum (s := Finset.range l) fun j hj =>
      each j ((Finset.mem_range.mp hj).trans_le hl)
    rw [← Finset.mul_sum,Finset.sum_range_sub (fun j => (t (j+2))^μ)] at h
    have h₀ := start 2 (by omega) le_rfl (by omega)
    unfold A μ at h ⊢
    linarith only [h,h₀]
  have hi' := Paper.history_bound true t H F (n := n) (B := 3*b) hμ hμ₁ hA
    (by positivity) (fun j h j' => pos j h (j'.trans him))
    (fun j h => inc j (h.trans_le him))
  have small (_ : true=true) (j : ℕ) (hj : j < n) :
      4*(3*b)*(t (j+3)-t (j+2)) ≤ 1 := by
    have h := (step (j+2) (by omega) (by omega)).1
    linarith only [h]
  apply (hi' small first sum ?_).trans_eq
  · simp only [↓reduceIte,A,μ]
    ring_nf
  intro j hj M h₀ h₁ h₂
  have ht := pos (j+3) (by omega) (by omega)
  have hk := sub_nonneg.mpr (inc (j+2) (by omega)).le
  have hh : H (j+3)+H (j+2)+H (j+1) ≤ 3*M := by linarith only [h₀,h₁,h₂ rfl]
  have hc : 0 ≤ (t (j+3)-t (j+2))*(μ/6/t (j+3)+b) := by positivity
  apply (step (j+2) (by omega) (by omega)).2.2.trans
  refine (add_le_add (mul_le_mul_of_nonneg_left hh hc) (le_refl (F j))).trans_eq ?_
  ring

end CNSAV
