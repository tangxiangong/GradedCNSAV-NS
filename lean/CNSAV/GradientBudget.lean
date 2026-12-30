import CNSAV.HistoryBound
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Weighted comparison for the gradient recurrence. Both earlier
gradients are retained. The source is controlled only in a cumulative
norm, as required by the time integral of the second Stokes derivative. -/
namespace CNSAV.Paper
open scoped BigOperators

/-- The algebraic factor absorbs the singular coefficient of the two
histories and the exponential factor covers the CN part. -/
noncomputable def gradientWeight (μ B t : ℝ) := t^μ*Real.exp (4*B*t)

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
  intro m hm hn
  by_cases early : m ≤ 2
  · have ht := pos m hm hn
    have he := Real.one_le_exp_iff.mpr (show 0 ≤ 4*B*t m by positivity)
    rw [gradientWeight,← mul_assoc]
    exact (start m hm early).trans (le_trans
      (mul_le_mul_of_nonneg_right (by linarith only [hD] : D ≤ 2*D) (Real.rpow_nonneg ht.le _))
      (le_mul_of_one_le_right (by positivity) he))
  obtain ⟨n,rfl⟩ : ∃ n, m=n+2 := ⟨m-2,by omega⟩
  have first : G 1 ≤ 2*D*(t 2)^μ := by
    have ht := pos 1 le_rfl (by omega)
    have ht' := pos 2 (by omega) (by omega)
    exact (start 1 le_rfl (by omega)).trans
      (mul_le_mul (by linarith only [hD] : D ≤ 2*D)
        (Real.rpow_le_rpow ht.le (inc 1 (by omega)).le hμ.le) (by positivity) (by positivity))
  have sum (i : ℕ) (hi : i ≤ n) : G 2+(∑ j ∈ Finset.range i, source j) ≤
      D*((t (i+2))^μ+(t 2)^μ) := by
    apply (budget i (by omega)).trans
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (Real.rpow_nonneg (pos 2 (by omega) (by omega)).le _)) hD
  have h := history_bound false t G source (n := n) (B := 2*B)
    hμ h₁ hD (by positivity) (fun i hi hu => pos i hi (hu.trans hn))
    (fun i hi => inc i (hi.trans_le hn)) (by simp) first sum
  apply (h ?_).trans_eq
  · simp only [gradientWeight,Bool.false_eq_true,↓reduceIte]
    ring_nf
  intro j hj M h₀ h₁ _
  have ht := pos (j+3) (by omega) (by omega)
  have hk := sub_nonneg.mpr (inc (j+2) (by omega)).le
  have hh : G (j+2)+G (j+1) ≤ 2*M := by linarith only [h₀,h₁]
  refine (steps j (by omega)).trans (add_le_add le_rfl ?_)
  exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by ring)

end CNSAV.Paper
