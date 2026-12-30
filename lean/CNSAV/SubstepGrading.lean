import CNSAV.SubstepNodes

/-! The original partition estimates applied at an auxiliary scale to the reference solve. -/

namespace CNSAV.Paper
open Set Filter Finset Partition
open scoped Topology RealInnerProductSpace

variable {T α A d : ℝ} {N i j n m : ℕ} {t : ℕ → ℝ}
variable {L : ℕ} {g : Schedule T α A}

/-- Two-sided grading of the substeps in terms of their own
left-hand nodes and the auxiliary time scale. -/
theorem Schedule.child_bounds (g : Schedule T α A) (hL : 0 < L)
    (lo : 1 ≤ i) (hi : i < L*(g.N+2)) :
    let s := subTime g.t L i
    let δ := subTime g.t L (i+1)-s
    δ ≤ subBound A T α L*(s/T)^α*g.subscale L ∧
    (s/T)^α*g.subscale L ≤ subBound A T α L*δ := by
  intro s δ
  let F := Grading.factor (normalize A T α) α
  let ρ := subratio A T α L
  have hF : 0 < F := (zero_lt_one.trans_le g.grid.grading.one).trans_le g.grid.grading.factor_ge
  have hρ : 0 < ρ := by unfold ρ subratio Grading.ratio; positivity
  have hτ : 0 < g.size := g.grid.grading.tau_pos
  have hσ : 0 < g.subscale L := by unfold subscale; positivity
  have ht := g.grid.final_pos
  have ht' := Real.rpow_pos_of_pos ht α
  have hα : 0 ≤ α := by linarith [g.grid.lo]
  have hn : i/L < g.N+2 := (Nat.div_lt_iff_lt_mul hL).mpr (hi.trans_eq (Nat.mul_comm _ _))
  obtain ⟨hs,hs₁,hs₂⟩ := g.parent_node hL lo hi
  change 0 < s at hs
  let u := g.t (i/L+1)
  have hu : 0 < u := hs.trans_le hs₁
  let k₀ := u-g.t (i/L)
  have hk : 0 < k₀ := sub_pos.mpr (g.grid.inc _ hn)
  have eq : δ=k₀/L := by
    have e := subTime_length g.t hL (i/L) (Nat.mod_lt i hL)
    rw [Nat.div_add_mod] at e
    exact e
  obtain ⟨h₁,h₂⟩ := g.grid.grading.right_node hn
  simp only [k,Nat.add_sub_cancel] at h₁ h₂
  change k₀ ≤ F*g.size*u^α at h₁
  change g.size*u^α ≤ F*k₀ at h₂
  obtain ⟨h₃,h₄⟩ := g.subscale_bounds hL
  have h₅ : u^α ≤ ρ^α*s^α := by
    rw [← Real.mul_rpow hρ.le hs.le]
    exact Real.rpow_le_rpow hu.le hs₂ hα
  have h₆ : F*ρ^α*T^α ≤ subBound A T α L := (le_max_left _ _).trans (le_max_right _ _)
  have h₇ : L*F/T^α ≤ subBound A T α L := (le_max_right _ _).trans (le_max_right _ _)
  rw [eq,Real.div_rpow hs.le ht.le]
  constructor
  · calc
      k₀/L ≤ F*g.size*u^α/L := div_le_div_of_nonneg_right h₁ (by positivity)
      _ = F*(g.size/L)*u^α := by ring
      _ ≤ F*g.subscale L*(ρ^α*s^α) := mul_le_mul
        (mul_le_mul_of_nonneg_left h₃ hF.le) h₅ (by positivity) (by positivity)
      _ = F*ρ^α*T^α*(s^α/T^α)*g.subscale L := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₆
        (by positivity)) hσ.le
  · calc
      s^α/T^α*g.subscale L = g.subscale L*s^α/T^α := by ring
      _ ≤ g.size*u^α/T^α := div_le_div_of_nonneg_right
        (mul_le_mul h₄ (Real.rpow_le_rpow hs.le hs₁ hα) (by positivity) hτ.le) ht'.le
      _ ≤ F*k₀/T^α := div_le_div_of_nonneg_right h₂ ht'.le
      _ = L*F/T^α*(k₀/L) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right h₇ (by positivity)

/-- A reference partition has all the hypotheses used by the
time analysis. The auxiliary parameter need only bound its maximum. -/
theorem Schedule.reference_grid (g : Schedule T α A) (hL : 0 < L) :
    Partition (L*(g.N+2)-2) (subTime g.t L) (g.subscale L) α (subBound A T α L) T := by
  have h₂ := g.subcount hL
  have eq := Nat.sub_add_cancel h₂.le
  obtain ⟨he,hp,_⟩ := g.subpartition hL 0
  refine ⟨by omega,hp.zero,by rwa [eq],by rw [eq]; exact hp.inc,
    g.grid.lo,g.grid.hi,le_max_left _ _,?_,g.subfirst hL,?_,?_⟩
  · intro i hi
    apply le_trans _ (g.subscale_bounds hL).1
    rw [← g.submaximum hL]
    exact Finset.le_sup' (fun j => subTime g.t L (j+1)-subTime g.t L j)
      (Finset.mem_range.mpr hi)
  · exact fun _ lo hi => (g.child_bounds hL lo (hi.trans_eq eq)).1
  · exact fun _ lo hi => (g.child_bounds hL lo (hi.trans_eq eq)).2

end CNSAV.Paper
