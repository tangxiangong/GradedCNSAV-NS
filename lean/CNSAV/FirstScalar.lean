import CNSAV.NodalExtrema

/-! Scalar loss and its initial jump for the actual unpredicted mixed run. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Paper Paper.Partition
variable {κ β A C M r d α G T R ε : ℝ} {e : Element} {B : Radii Ω}
    {l : Level Ω A e} {K : Velocity Ω →L[ℝ] Velocity Ω} {x : Velocity Ω}
    {g : Schedule T α G} {f : ℝ → Velocity Ω}
variable {c : TimeChoice} {D : ℝ}
    {i m : ℕ}
variable {a b : ℝ} {L : ℕ → Level Ω A e} {grids : ℕ → Schedule T α G}
open StartupLoss
variable {Z : ℕ → Velocity Ω} {k δ : ℝ}

/-- The exact first equation of an unpredicted run after inserting
both initial values and the first backward Euler weights. -/
theorem Run.euler (b : Run l g x) :
    Step 1 1 (g.t 1) 1 (1/T) (beta (1/T) g.t 0)
      (stokesOperator l.space.identify).toLinearMap (l.first x) (b.U 1)
      (l.projectTo x) (b.S 1) 1 := by
  have h := b.equations.step 0 (by omega)
  simp only [history,show 0 < 2 from by decide,if_true,savWeight,g.grid.zero,sub_zero,
    b.equations.initial,b.equations.scalar] at h
  exact h

/-- The size of the actual Schur response, including the exponential
factor at the first backward Euler step. -/
noncomputable def Level.schurScale (l : Level Ω A e) (g : Schedule T α G) (x : Velocity Ω) :=
  g.t 1*beta (1/T) g.t 0*Real.sqrt (l.schur g.first x)

/-- The first scalar is bounded by the stated Schur fraction in terms
of the fixed datum, without any positivity requirement on that scalar. -/
theorem Run.fraction (b : Run l g x) :
    |b.S 1| ≤ (1+l.schurScale g x*‖x‖)/(1+(l.schurScale g x)^2) := by
  have ha := euler_fraction l.space.identify g.first zero_le_one g.grid.damping.1.le
    (Real.exp_pos _) (l.response_eq g.first x) b.euler
  have hn : 0 ≤ l.schurScale g x :=
    mul_nonneg (mul_pos g.first (Real.exp_pos _)).le (Real.sqrt_nonneg _)
  rw [le_div_iff₀ (by positivity)]
  exact ha.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (l.contraction x) hn))

/-- Retaining the initial scalar jump controls the greatest positive
scalar, including all later Crank–Nicolson endpoints. -/
theorem Run.jump_bound (b : Run l g x) :
    b.maxScalar^2 ≤ 1+‖x‖^2-|b.S 1-1|^2 := by
  obtain ⟨i,hi,hmax⟩ := Finset.exists_mem_eq_sup' (s := Finset.range (g.N+2))
    ⟨0,Finset.mem_range.mpr (by omega)⟩ (fun i => |b.S (i+1)|)
  have h := b.euler.energy
  simp only [CNSAV.stage,scalarStage,one_smul,one_mul,sub_self,zero_smul,zero_mul,add_zero,
    ContinuousLinearMap.coe_coe,stokesOperator_energy] at h
  have hp : 0 ≤ 2*g.t 1*(‖l.space.identify.symm (b.U 1)‖^2+1/T*b.S 1^2) := by
    have := g.first
    have := g.grid.final_pos
    positivity
  have hl := b.equations.after_one g.grid (show 1 ≤ i+1 by omega) (Finset.mem_range.mp hi)
  rw [Run.maxScalar,hmax,sq_abs,sq_abs]
  linarith only [h,hp,hl,sq_nonneg ‖b.U (i+1)‖,sq_nonneg ‖b.U 1-l.projectTo x‖,
    pow_le_pow_left₀ (norm_nonneg _) (l.contraction x) 2]

/-- A deficit in the maximum precludes the correct scalar even
at the single fixed final time. -/
theorem Run.terminal_gap (b : Run l g x) (h : b.deficit) :
    exactSAV (1/T) T/2 ≤ |b.S (g.N+2)-exactSAV (1/T) T| := by
  have hh := h (g.N+2) (by omega) le_rfl
  exact le_trans (by linarith only [hh,le_abs_self (b.S (g.N+2))] :
    exactSAV (1/T) T/2 ≤ -(b.S (g.N+2)-exactSAV (1/T) T)) (neg_le_abs _)

end CNSAV.Domain
