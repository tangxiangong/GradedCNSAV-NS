import CNSAV.ComparisonCells

/-! Summation of the tested unpredicted momentum equations and the exact factor of one half from the scalar deficit. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Paper Paper.Partition
variable {A α G T R ε δ s t : ℝ} {e : Element} {l : Level Ω A e}
    {L : ℕ → Level Ω A e} {x y z : Velocity Ω} {f : ℝ → Velocity Ω}
    {g : Schedule T α G} {grids : ℕ → Schedule T α G} {i m n : ℕ}
    {b : ∀ i, Run (L i) (grids i) x}

namespace Run
variable (v : Run l g x)

/-- Increment plus diffusion over all complete time intervals in
the observation window. -/
noncomputable def balance (z : Velocity Ω) (s t : ℝ) :=
  ⟪v.velocity (cutoff g.N g.t t),z⟫-⟪v.velocity (g.ceilNode s),z⟫+
    g.innerSum s t (v.testDiffusion z)

/-- The signed nonlinear load equals minus the tested linear terms
after summing the actual equations at the selected indices. -/
theorem summed_balance (h : g.Inner s t) (z : Velocity Ω) :
    v.balance z s t= -g.innerSum s t (fun n => v.factor n*v.testConvection z n) := by
  rw [balance,← Schedule.sum_increments (fun n => ⟪v.velocity n,z⟫) h.order.le,
    Schedule.innerSum,Schedule.innerSum,← Finset.sum_add_distrib,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  have ht := (Finset.mem_Ico.mp hn).2.trans h.right
  have he := v.momentum z ht
  rw [mul_add,← add_assoc] at he
  exact eq_neg_of_add_eq_zero_left he

/-- The absolute summed convection cannot exceed half the sum
of the absolute unweighted loads times their step lengths. -/
theorem summed_bound (h : g.Inner s t) (hs : v.deficit) (z : Velocity Ω) :
    |v.balance z s t| ≤ (1:ℝ)/2*g.innerSum s t (fun n => |v.testConvection z n|) := by
  rw [v.summed_balance h,abs_neg,Schedule.innerSum,Schedule.innerSum,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro n hn
  obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hn
  have ht := h₂.trans h.right
  have hk := sub_pos.mpr (g.grid.inc n ht)
  have hc := v.half hs (by have := h.starts; omega) ht
  rw [abs_mul,abs_mul,abs_of_pos hk,mul_left_comm ((1:ℝ)/2)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (abs_nonneg _)) hk.le

end Run

end CNSAV.Domain
