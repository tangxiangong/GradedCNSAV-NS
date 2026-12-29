import CNSAV.LocalErrorBudget
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Weighted comparison for the gradient recurrence. Both earlier
gradients are retained. The source is controlled only in a cumulative
norm, as required by the time integral of the second Stokes derivative. -/
namespace CNSAV.Paper
open scoped BigOperators

/-- The algebraic factor absorbs the singular coefficient of the two
histories and the exponential factor covers the CN part. -/
noncomputable def gradientWeight (μ B t : ℝ) := t^μ*Real.exp (4*B*t)

/-- The weight is increasing on the nonnegative half-line. -/
theorem gradientWeight_mono {μ B s t : ℝ} (hμ : 0 < μ) (hB : 0 ≤ B)
    (hs : 0 ≤ s) (ht : s ≤ t) : gradientWeight μ B s ≤ gradientWeight μ B t := by
  have ht₀ := hs.trans ht
  unfold gradientWeight
  gcongr

/-- Both previous energies with their factor of two fit into half
the increment of the comparison weight. There is no step ratio here. -/
theorem gradient_increment {μ B s t : ℝ} (hμ : 0 < μ) (h₁ : μ ≤ 1) (hB : 0 ≤ B)
    (hs : 0 < s) (hst : s < t) :
    (t-s)*(μ/4/t+B)*(4*gradientWeight μ B s) ≤
      gradientWeight μ B t-gradientWeight μ B s := by
  have ht := hs.trans hst
  have hk := sub_nonneg.mpr hst.le
  have hpow := (le_div_iff₀ hμ).mp (graded_power_increment hs.le ht hμ h₁)
  rw [Real.rpow_sub_one ht.ne'] at hpow
  have hstp := Real.rpow_le_rpow hs.le hst.le hμ.le
  have hq := mul_le_mul_of_nonneg_left hstp (show 0 ≤ (t-s)*(μ/4/t+B) by positivity)
  have hexp := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (4*B*(t-s)))
    (Real.exp_pos (4*B*s)).le
  rw [← Real.exp_add,show 4*B*s+4*B*(t-s)=4*B*t by ring] at hexp
  have h₀ := mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg ht.le μ)
  have h₂ := mul_le_mul_of_nonneg_right hpow (Real.exp_pos (4*B*s)).le
  have h₃ := mul_le_mul_of_nonneg_right hq (Real.exp_pos (4*B*s)).le
  unfold gradientWeight
  simp only [div_eq_mul_inv _ t] at h₂ h₃ ⊢
  linarith only [h₀,h₂,h₃]

/-- Prefix comparison for an integrable source and two previous
energies. The first two positive values are supplied by the Euler
estimates. For j starting at zero, source j belongs to step j+3. -/
theorem gradient_comparison (t G source : ℕ → ℝ) {N : ℕ} {μ B D : ℝ}
    (hμ : 0 < μ) (h₁ : μ ≤ 1) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (pos : ∀ i, 1 ≤ i → i ≤ N+2 → 0 < t i)
    (inc : ∀ i < N+2, t i < t (i+1))
    (start : ∀ i, 1 ≤ i → i ≤ 2 → G i ≤ D*(t i)^μ)
    (budget : ∀ m ≤ N, G 2+(∑ j ∈ Finset.range m, source j) ≤ D*(t (m+2))^μ)
    (steps : ∀ j < N, G (j+3)-G (j+2) ≤ source j+
      (t (j+3)-t (j+2))*(μ/4/t (j+3)+B)*(G (j+2)+G (j+1))) :
    ∀ m, 1 ≤ m → m ≤ N+2 → G m ≤ 2*D*gradientWeight μ B (t m) := by
  let W := fun i => gradientWeight μ B (t i)
  have hW (i : ℕ) (hi : 1 ≤ i) (hn : i ≤ N+2) : (t i)^μ ≤ W i := by
    have ht := pos i hi hn
    exact le_mul_of_one_le_right (Real.rpow_nonneg ht.le _) (Real.one_le_exp_iff.mpr (by positivity))
  have hpos (i : ℕ) (hi : 1 ≤ i) (hn : i ≤ N+2) : 0 ≤ W i :=
    (Real.rpow_nonneg (pos i hi hn).le _).trans (hW i hi hn)
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm hN
    by_cases early : m ≤ 2
    · have h := (start m hm early).trans (mul_le_mul_of_nonneg_left (hW m hm hN) hD)
      change G m ≤ 2*D*W m
      linarith only [h,mul_nonneg hD (hpos m hm hN)]
    obtain ⟨l,rfl⟩ : ∃ l, m=l+2 := ⟨m-2,by omega⟩
    have each (j : ℕ) (hj : j < l) :
        G (j+3)-G (j+2) ≤ source j+D*(W (j+3)-W (j+2)) := by
      have hs := pos (j+2) (by omega) (by omega)
      have ht := inc (j+2) (by omega)
      have hp := hs.trans ht
      have hmono : W (j+1) ≤ W (j+2) := gradientWeight_mono hμ hB
        (pos (j+1) (by omega) (by omega)).le (inc (j+1) (by omega)).le
      have hprev : G (j+2)+G (j+1) ≤ D*(4*W (j+2)) := by
        have h₂ : G (j+2) ≤ 2*D*W (j+2) := ih (j+2) (by omega) (by omega) (by omega)
        have h₁ : G (j+1) ≤ 2*D*W (j+1) := ih (j+1) (by omega) (by omega) (by omega)
        linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hmono hD]
      have cost := mul_le_mul_of_nonneg_left (gradient_increment hμ h₁ hB hs ht) hD
      apply (steps j (by omega)).trans
      refine add_le_add le_rfl ?_
      have hcoeff : 0 ≤ (t (j+3)-t (j+2))*(μ/4/t (j+3)+B) :=
        mul_nonneg (sub_nonneg.mpr ht.le) (by positivity)
      exact (mul_le_mul_of_nonneg_left hprev hcoeff).trans
        (le_trans (le_of_eq (by unfold W; ring)) cost)
    have total := Finset.sum_le_sum (s := Finset.range l)
      (fun j hj => each j (Finset.mem_range.mp hj))
    rw [Finset.sum_range_sub (fun j => G (j+2)),Finset.sum_add_distrib,← Finset.mul_sum,
      Finset.sum_range_sub (fun j => W (j+2))] at total
    have spent := (budget l (by omega)).trans (mul_le_mul_of_nonneg_left (hW (l+2) hm hN) hD)
    change G (l+2) ≤ 2*D*W (l+2)
    linarith only [total,spent,mul_nonneg hD (hpos 2 (by omega) (by omega))]

end CNSAV.Paper
