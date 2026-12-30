import CNSAV.PositivePartition

/-! A positive reference partition formed by equal subdivisions of every original interval. Even subdivisions sample the exact midpoint. -/

namespace CNSAV.Paper
open Set Filter Finset Partition
open scoped Topology RealInnerProductSpace

variable {T α A d : ℝ} {N i j n m : ℕ} {t : ℕ → ℝ}
variable {L : ℕ} {g : Schedule T α A}

/-- Node i in a subdivision by L. At a coarse endpoint the remainder
is zero and the original node is retained exactly. -/
noncomputable def subTime (t : ℕ → ℝ) (L i : ℕ) :=
  t (i/L)+(t (i/L+1)-t (i/L))*((i%L:ℕ):ℝ)/(L:ℝ)

/-- Every original endpoint is preserved. -/
theorem subTime_node (t : ℕ → ℝ) (hL : 0 < L) (i : ℕ) : subTime t L (L*i)=t i := by
  simp [subTime,Nat.mul_div_cancel_left _ hL]

/-- Location of a local substep node including both endpoints. -/
theorem subTime_local (t : ℕ → ℝ) (hL : 0 < L) (i : ℕ) (hj : j ≤ L) :
    subTime t L (L*i+j)=t i+(t (i+1)-t i)*(j:ℝ)/L := by
  rcases hj.eq_or_lt with hj|hj
  · subst j
    rw [← Nat.mul_succ,subTime_node t hL]
    rw [mul_div_cancel_right₀ _ (by positivity : (L:ℝ) ≠ 0)]
    ring
  · have h : (L*i+j)/L=i := by
      rw [Nat.add_comm,Nat.add_mul_div_left _ _ hL,Nat.div_eq_of_lt hj,zero_add]
    rw [subTime,h,Nat.mul_add_mod,Nat.mod_eq_of_lt hj]

/-- Exact common length of all substeps of one parent step. -/
theorem subTime_length (t : ℕ → ℝ) (hL : 0 < L) (i : ℕ) (hj : j < L) :
    subTime t L (L*i+j+1)-subTime t L (L*i+j)=(t (i+1)-t i)/L := by
  rw [Nat.add_assoc,subTime_local t hL _ hj,subTime_local t hL _ hj.le]
  push_cast
  ring

/-- Consecutive nodes increase even at transitions between parents. -/
theorem subTime_inc (g : Schedule T α A) (hL : 0 < L) (hi : i < L*(g.N+2)) :
    subTime g.t L i < subTime g.t L (i+1) := by
  have hn : i/L < g.N+2 := (Nat.div_lt_iff_lt_mul hL).mpr (hi.trans_eq (Nat.mul_comm _ _))
  have h := subTime_length g.t hL (i/L) (Nat.mod_lt i hL)
  rw [Nat.div_add_mod] at h
  exact sub_pos.mp (h.symm ▸ div_pos (sub_pos.mpr (g.grid.inc _ hn)) (by positivity : 0 < (L:ℝ)))

/-- At the half-index the physical time is the arithmetic midpoint
of the given parent interval. -/
theorem subTime_middle (t : ℕ → ℝ) (hL : 0 < L) (i : ℕ) :
    subTime t (2*L) (2*L*i+L)=(t i+t (i+1))/2 := by
  rw [subTime_local t (by omega : 0 < 2*L) i (by omega : L ≤ 2*L)]
  push_cast
  field_simp
  ring

/-- Number of predicted intervals of the reference solve. -/
noncomputable def Schedule.subCut (g : Schedule T α A) (L : ℕ) (d : ℝ) :=
  cutoff (L*(g.N+2)-2) (subTime g.t L) d

/-- All reference substeps belong to a positive partition with
the correct last time and the same physical prediction test. -/
theorem Schedule.subpartition (g : Schedule T α A) (hL : 0 < L) (d : ℝ) :
    subTime g.t L (L*(g.N+2))=T ∧
    PositivePartition (L*(g.N+2)) (g.subCut L d) (subTime g.t L) ∧
    PredictionMask (L*(g.N+2)) (g.subCut L d) (subTime g.t L) d := by
  have h₀ : subTime g.t L 0=0 := by simp [subTime,g.grid.zero]
  have h₂ : 2 ≤ L*(g.N+2) :=
    le_trans (by omega : 2 ≤ g.N+2) (Nat.le_mul_of_pos_left _ hL)
  exact ⟨(subTime_node g.t hL _).trans g.grid.final,
    positive_cutoff h₂ h₀ (fun _ => subTime_inc g hL) d⟩

end CNSAV.Paper
