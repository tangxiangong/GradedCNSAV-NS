import CNSAV.ComparisonRun

/-! Momentum in the fixed mass space and the uniform bound
on the coefficient of the quadratic term after the first step. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {A : ℝ} {x y z : Velocity Ω} {K : Velocity Ω →L[ℝ] Velocity Ω}
open Paper
variable {e : Element} {l : Level Ω A e} {z₁ : Velocity Ω}
    {L : ℕ → Level Ω A e} {i₁ : ℕ}
open StartupLoss
variable {k a C : ℝ} {Z : ℕ → Velocity Ω} {τ α A₀ T : ℝ} {N : ℕ} {t : ℕ → ℝ}
variable {g : Schedule T α A₀} {n m : ℕ}

/-- Velocity used in the linear term at a comparison step. -/
noncomputable def Run.average (b : Run l g x) (n : ℕ) :=
  stage (savWeight n) (b.velocity (n+1)) (b.velocity n)

/-- The actual coefficient multiplying each convective load. -/
noncomputable def Run.factor (b : Run l g x) (n : ℕ) :=
  beta (1/T) g.t n*scalarStage (savWeight n) (b.S (n+1)) (b.S n)

/-- The mass projection fixes the computed velocity average. -/
theorem Run.project_average (b : Run l g x) (n : ℕ) :
    l.projectTo (b.average n)=stage (savWeight n) (b.U (n+1)) (b.U n) := by
  simp only [average,stage,velocity,map_add,map_smul,Level.fixed]

/-- The projection fixes the actual unequal-step extrapolation,
including the two one-point histories. -/
theorem Run.project_history (b : Run l g x) (n : ℕ) :
    l.projectTo (history g.t b.velocity n)=history g.t b.U n := by
  unfold history
  split <;> simp only [velocity,map_sub,map_smul,Level.fixed]

set_option maxHeartbeats 950000 in
/-- The momentum equation paired with a fixed physical test,
with both discrete forms evaluated on the embedded velocities. -/
theorem Run.momentum (b : Run l g x) (z : Velocity Ω) (hn : n < g.N+2) :
    ⟪b.velocity (n+1),z⟫-⟪b.velocity n,z⟫+
      (g.t (n+1)-g.t n)*(l.diffusion z (b.average n)+
        b.factor n*l.trilinear z (history g.t b.velocity n) (history g.t b.velocity n))=0 := by
  have h := (b.equations.step n hn).test (l.projectTo z)
  simp only [inner_sub_left,l.pair z (b.U (n+1)),l.pair z (b.U n),mul_one,
    ContinuousLinearMap.coe_coe] at h
  rw [Level.diffusion,Level.trilinear,b.project_average,b.project_history]
  rw [mul_add,← add_assoc,factor,← mul_assoc,← mul_assoc]
  exact h

/-- Every tested coefficient in the interior time interval is
at most one half in modulus, regardless of the sign of the scalar. -/
theorem Run.half (b : Run l g x) (h : b.deficit) (hn : 1 ≤ n) (ht : n < g.N+2) :
    |b.factor n| ≤ 1/2 := by
  have hs : |scalarStage (savWeight n) (b.S (n+1)) (b.S n)| ≤ exactSAV (1/T) T/2 := by
    have he := h n hn ht.le
    have hf := h (n+1) (by omega) ht
    rw [abs_le] at he hf ⊢
    unfold scalarStage savWeight
    split <;> constructor <;> linarith
  have hb : 0 < beta (1/T) g.t n := Real.exp_pos _
  rw [factor,abs_mul,abs_of_pos hb]
  linarith only [g.beta_bound ht,mul_le_mul_of_nonneg_left hs hb.le]

end CNSAV.Domain
