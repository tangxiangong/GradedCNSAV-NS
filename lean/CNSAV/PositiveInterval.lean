import CNSAV.WorkBounds

/-! Second-order control on a physical time interval with its exact overlap weights. -/

namespace CNSAV.Paper
open Set Filter
open scoped Topology RealInnerProductSpace
variable {T α A : ℝ} {m n : ℕ}
open MeasureTheory
namespace Schedule
variable (g : Schedule T α A) {a D x r : ℝ} {i : ℕ}

/-- Length of the portion of a step after the specified positive time. -/
noncomputable def overlap (g : Schedule T α A) (a : ℝ) (i : ℕ) :=
  volume.real (Ioc (g.t (i-1)) (g.t i) ∩ Ioc a T)

/-- Closed expression also covering an interval cut through the middle. -/
theorem overlap_eq (hi' : i ≤ g.N+2) :
    g.overlap a i = max (g.t i-max (g.t (i-1)) a) 0 := by
  rw [overlap,Ioc_inter_Ioc,inf_eq_left.mpr (g.top hi'),Real.volume_real_Ioc]

/-- Overlap is bounded by the full step and vanishes before the window. -/
theorem overlap_bounds (a : ℝ) (hi : 1 ≤ i) (hi' : i ≤ g.N+2) :
    g.overlap a i ∈ Icc 0 (k g.t i) ∧ (g.t i ≤ a → g.overlap a i=0) := by
  rw [g.overlap_eq hi']
  refine ⟨⟨le_max_right _ _,max_le ?_ (g.increment hi hi').1.le⟩,
    fun he => max_eq_right (sub_nonpos.mpr (he.trans (le_max_right _ _)))⟩
  exact sub_le_sub_left (le_max_left _ _) _

/-- Remove the singular node weight on a fixed positive interval,
keeping its cost independent of the actual step and the spatial mesh. -/
theorem positive (ha : 0 < a) (hi : 1 ≤ i) (hi' : i ≤ g.N+2) (ht : a ≤ g.t i)
    (hr : r ≤ 0) (h : x ≤ D*(k g.t i)^2*(g.t i)^r) :
    x ≤ |D| *a^r*g.size^2 := by
  have ht' := ha.trans_le ht
  have h₀ := (g.increment hi hi').1
  rw [mul_right_comm |D|]
  exact h.trans (mul_le_mul (mul_le_mul (le_abs_self _) (pow_le_pow_left₀ h₀.le
    (g.increment hi hi').2 2) (sq_nonneg _) (abs_nonneg _))
      (Real.rpow_le_rpow_of_nonpos ha ht hr) (by positivity) (by positivity))

/-- Restrict the square sum over every suffix to the actual physical
overlap of the steps with a fixed interval. -/
theorem restrict_sum (ha : 0 < a) (ha' : a ≤ T) (F : ℕ → ℝ)
    (h : ∀ m, 1 ≤ m → m ≤ g.N+2 →
      Real.sqrt (∑ i ∈ Finset.Icc m (g.N+2), k g.t i*(F i)^2) ≤
        D*(k g.t m)^2*(g.t m)^(-(2:ℝ))) :
    Real.sqrt (∑ i ∈ Finset.Icc 1 (g.N+2), g.overlap a i*(F i)^2) ≤
      |D| *a^(-(2:ℝ))*g.size^2 := by
  classical
  have he : ∃ m, 1 ≤ m ∧ m ≤ g.N+2 ∧ a ≤ g.t m :=
    ⟨g.N+2,by omega,le_rfl,ha'.trans g.grid.final.ge⟩
  let m := Nat.find he
  obtain ⟨hm,hm',ht⟩ := Nat.find_spec he
  apply le_trans _ (g.positive ha hm hm' ht (by norm_num) (h m hm hm'))
  apply Real.sqrt_le_sqrt
  have hz : (∑ i ∈ Finset.Icc m (g.N+2), g.overlap a i*(F i)^2) =
      ∑ i ∈ Finset.Icc 1 (g.N+2), g.overlap a i*(F i)^2 := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc hm le_rfl) ?_
    intro i hi hin
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hi
    have h₃ : i < Nat.find he := lt_of_not_ge
      (fun hh => hin (Finset.mem_Icc.mpr ⟨hh,h₂⟩))
    have hl : g.t i < a := lt_of_not_ge (fun ht' => Nat.find_min he h₃ ⟨h₁,h₂,ht'⟩)
    rw [(g.overlap_bounds a h₁ h₂).2 hl.le,zero_mul]
  rw [← hz]
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hi
  exact mul_le_mul_of_nonneg_right (g.overlap_bounds a (hm.trans h₁) h₂).1.2 (sq_nonneg _)

end Schedule

end CNSAV.Paper
