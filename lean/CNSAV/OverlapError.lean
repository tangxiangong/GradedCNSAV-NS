import CNSAV.MidpointSamples

/-! The overlap norm and a positive-time comparison principle with the attained maximum of the original grid. -/

namespace CNSAV.Paper
open Set Filter Finset Partition
open scoped Topology RealInnerProductSpace

variable {T α A d : ℝ} {N i j n m : ℕ} {t : ℕ → ℝ}
variable {L : ℕ} {g : Schedule T α A}
variable {a : ℝ}

/-- The discrete norm over the exact observed part of every interval. -/
noncomputable def Schedule.observed (g : Schedule T α A) (a : ℝ) (F : ℕ → ℝ) :=
  Real.sqrt (∑ i ∈ Finset.Icc 1 (g.N+2), g.overlap a i*(F i)^2)

/-- A pointwise bound on every contributing step controls the measured
norm. This also covers the degenerate window ending at its start. -/
theorem Schedule.observed_bound (g : Schedule T α A) (ha : 0 < a) (ha' : a ≤ T)
    (F : ℕ → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hF : ∀ i, 1 ≤ i → i ≤ g.N+2 → a ≤ g.t i → F i ∈ Icc 0 (b*g.size^2)) :
    g.observed a F ≤ Real.sqrt (T-a)*b*g.size^2 := by
  have hs : ∑ i ∈ Finset.Icc 1 (g.N+2), g.overlap a i*(F i)^2 ≤
      ∑ i ∈ Finset.Icc 1 (g.N+2), g.overlap a i*(b*g.size^2)^2 := by
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hi
    obtain ⟨hw,hz⟩ := g.overlap_bounds a lo hi
    rcases le_total a (g.t i) with ht|ht
    · obtain ⟨h₀,h₁⟩ := hF i lo hi ht
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ h₁ _) hw.1
    · rw [hz ht,zero_mul,zero_mul]
  rw [← Finset.sum_mul,g.overlap_sum ha.le ha'] at hs
  exact (Real.sqrt_le_sqrt hs).trans_eq (by rw [Real.sqrt_mul (sub_nonneg.mpr ha'),
    Real.sqrt_sq (by positivity : 0 ≤ b*g.size^2),mul_assoc])

end CNSAV.Paper
