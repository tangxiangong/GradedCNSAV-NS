import CNSAV.InteriorError

/-! Actual nodal maxima for the two conclusions of the
comparison proposition, omitting the initial scalar and velocity. -/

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
variable {k a C : ℝ} {Z : ℕ → Velocity Ω} {τ α A₀ T : ℝ} {N : ℕ} {t : ℕ → ℝ}
variable {g : Schedule T α A₀} {n m : ℕ}
variable {η ρ δ ε : ℝ} {f : ℝ → Velocity Ω}
variable {s t₁ : ℝ} {grids : ℕ → Schedule T α A₀}

/-- Greatest scalar modulus over the positive nodes. -/
noncomputable def Run.maxScalar (b : Run l g x) :=
  (Finset.range (g.N+2)).sup' ⟨0,Finset.mem_range.mpr (by omega)⟩
    (fun i => |b.S (i+1)|)

/-- Greatest velocity error over positive nodes in the given
closed interval, with value zero if there are no such nodes. -/
noncomputable def Run.maxError (b : Run l g x) (f : ℝ → Velocity Ω) (s t₁ : ℝ) :=
  (Finset.range (g.N+2)).sup' ⟨0,Finset.mem_range.mpr (by omega)⟩
    (fun i => if g.t (i+1) ∈ Icc s t₁ then ‖b.velocity (i+1)-f (g.t (i+1))‖ else 0)

/-- The pointwise deficit bounds the scalar maximum. -/
theorem Run.scalar_max (b : Run l g x) (h : b.deficit) :
    b.maxScalar ≤ exactSAV (1/T) T/2 :=
  Finset.sup'_le _ _ (fun i hi => h (i+1) (by omega) (Finset.mem_range.mp hi))

/-- An actual offending node gives the same lower bound on
the maximum, including on grids not aligned with the interval. -/
theorem Run.error_max (b : Run l g x)
    (h : ∃ i, 1 ≤ i ∧ i ≤ g.N+2 ∧ g.t i ∈ Icc s t₁ ∧ ε < ‖b.velocity i-f (g.t i)‖) :
    ε < b.maxError f s t₁ := by
  obtain ⟨i,hi,hi',ht,hv⟩ := h
  cases i with
  | zero => omega
  | succ i =>
    exact hv.trans_le ((if_pos ht).ge.trans (Finset.le_sup'
      (fun j => if g.t (j+1) ∈ Icc s t₁ then ‖b.velocity (j+1)-f (g.t (j+1))‖ else (0:ℝ))
      (Finset.mem_range.mpr hi')))

end CNSAV.Domain
