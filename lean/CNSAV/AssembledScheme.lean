import CNSAV.AssembledResponse

/-! Complete finite-sum calculation for endpoints and predictors, equivalent to the weighted equations on arbitrary meshes. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter Paper
open scoped ContDiff RealInnerProductSpace Topology ENNReal

variable {Ω : Polygon} {A : ℝ} {e : Element} {l : Level Ω A e}

namespace Assembly
variable (a : Assembly l) {q : StreamSpace l} {i j n N : ℕ} {t : ℕ → ℝ}
    {x y z : l.space.mass} {u f : Velocity Ω} {p : Scalar Ω}
    {T d k c θ γ β : ℝ} {U Y : ℕ → l.space.mass} {S : ℕ → ℝ}

/-- Step performed from the finite matrices, at left index n. -/
def Step (j : ℕ) (t : ℕ → ℝ) (T : ℝ)
    (U Y : ℕ → l.space.mass) (S : ℕ → ℝ) (n : ℕ) :=
  let k := t (n+1)-t n
  ∃ q a₀ w p b, a.Stream (history t U n) q ∧
    a.Responses q (velocityWeight j t n) k (savWeight n*k)
      (1/T) (beta (1/T) t n) (U n) (U (n+1)) (Y n)
      (S n) (scalarStage (savWeight n) (S (n+1)) (S n)) (n < j) a₀ w p b

/-- Equivalence of the finite step and the physical mixed step. -/
theorem step_iff :
    a.Step j t T U Y S n ↔ ∃ q a₀ w p b, l.EndpointStep j t T U Y S n q a₀ w p b := by
  constructor
  · rintro ⟨q,a₀,w,p,b,hq,hy⟩
    exact ⟨q,a₀,w,p,b,(a.stream_iff _ _).mp hq,
      (a.responses_iff hq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hy⟩
  · rintro ⟨q,a₀,w,p,b,hq,hy⟩
    let r : StreamSpace l := ⟨q,hq.1⟩
    have hr := (a.stream_iff (history t U n) r).mpr hq
    exact ⟨r,a₀,w,p,b,hr,(a.responses_iff hr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr hy⟩

/-- Assembled discrete system for a load vector B on the full
velocity test space. Only finite sums and algebraic operations on
the trial spaces occur in these equations. -/
structure System (a : Assembly l) (N j : ℕ) (t : ℕ → ℝ) (T : ℝ)
    (B : l.space.pair.vel → ℝ) (U Y : ℕ → l.space.mass) (S : ℕ → ℝ) : Prop where
  /-- Assembled initial saddle point problem. -/
  initial : ∃ p, a.Tested 0 (U 0) 0 (fun v => -B v) p
  /-- Unit initial scalar. -/
  scalar : S 0=1
  /-- The second slot reverts to the original extrapolation. -/
  tail : ∀ n, j ≤ n → n < N → Y n=history t U n
  /-- Actual assembled systems, including both starts. -/
  advance : ∀ n < N, a.Step j t T U Y S n

/-- The complete assembled run and physical system determine
the same trajectories, before imposing any step-size restriction. -/
theorem system_iff {B : l.space.pair.vel → ℝ} (hb : ∀ v, B v=⟪u,(v : Velocity Ω)⟫) :
    a.System N j t T B U Y S ↔ l.EndpointScheme N j t T u U Y S := by
  have hn (v : l.space.pair.vel) : -B v=⟪-u,(v : Velocity Ω)⟫ := by
    rw [inner_neg_left,hb]
  constructor
  · rintro ⟨⟨p,hp⟩,hs,ht,h⟩
    exact ⟨⟨p,(a.tested_iff hn _ _ _ _).mp hp⟩,hs,ht,fun n h₁ => a.step_iff.mp (h n h₁)⟩
  · rintro ⟨⟨p,hp⟩,hs,ht,h⟩
    exact ⟨⟨p,(a.tested_iff hn _ _ _ _).mpr hp⟩,hs,ht,fun n h₁ => a.step_iff.mpr (h n h₁)⟩

/-- Exact comparison of a finite assembly with the equations used
for stability and error estimates. -/
theorem weighted_iff {B : l.space.pair.vel → ℝ} (hb : ∀ v, B v=⟪u,(v : Velocity Ω)⟫)
    (b : l.Algorithm T u) (ht : PositivePartition N j t) :
    a.System N j t T B U Y S ↔
      WeightedTrajectory N j t 1 (1/T) (l.projectTo u) l.space.identify l.convection U Y S :=
  (a.system_iff hb).trans (b.equivalent ht U Y S)

end Assembly

end CNSAV.Experiment
