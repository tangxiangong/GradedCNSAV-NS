import CNSAV.UnpredictedMixed
import CNSAV.DeficitSequence

/-! Uniqueness and extraction of actual offending nodes from the mixed comparison. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Paper Paper.Partition
variable {κ β A C M r d α G T R ε : ℝ} {e : Element} {B : Radii Ω}
    {l : Level Ω A e} {K : Velocity Ω →L[ℝ] Velocity Ω} {x : Velocity Ω}
    {g : Schedule T α G} {f : ℝ → Velocity Ω}
open StartupLoss
variable {U U' : ℕ → l.space.mass} {S S' : ℕ → ℝ} {n : ℕ}
variable {L : ℕ → Level Ω A e} {grids : ℕ → Schedule T α G} {j : ℕ → ℕ}

/-- All computed endpoints in the full mixed comparison are unique.
No condition on the size of a step relative to the diameter is needed. -/
theorem Level.UnpredictedScheme.unique (z : l.UnpredictedScheme g x U S)
    (z' : l.UnpredictedScheme g x U' S') (hn : n ≤ g.N+2) : U n=U' n ∧ S n=S' n :=
  z.run.equations.unique z'.run.equations g.grid.damping.1.le g.grid.inc n hn

/-- The stream function and the physical pressure for an actual
unpredicted interval are both uniquely determined, including step one. -/
theorem Level.UnpredictedScheme.multipliers (z : l.UnpredictedScheme g x U S)
    (st : Stable l.space.pair A) (hn : n < g.N+2) :
    ∃! b : Scalar Ω × Scalar Ω, l.UnpredictedStep g U S n b.1 b.2 := by
  obtain ⟨q,p,hq,hp,hs⟩ := z.advance n hn
  refine ⟨(q,p),⟨hq,hp,hs⟩,?_⟩
  rintro ⟨q',p'⟩ ⟨hq',hp',_⟩
  have h : q'=q := (l.unique_stream _).unique hq' hq
  subst q'
  have hk := sub_pos.mpr (g.grid.inc n hn)
  exact Prod.ext rfl (smul_right_injective (Scalar Ω) hk.ne' (Pair.Balance.unique st hp' hp))

/-- The scalar maximum controls the modulus at every positive node. -/
theorem Run.scalar_le_max (z : Run l g x) (lo : 1 ≤ n) (hi : n ≤ g.N+2) :
    |z.S n| ≤ z.maxScalar := by
  cases n with
  | zero => omega
  | succ n => exact Finset.le_sup' (fun i => |z.S (i+1)|) (Finset.mem_range.mpr hi)

/-- A positive lower bound on the finite maximum is attained at an
actual positive node inside the prescribed closed time interval. -/
theorem Run.large_node (z : Run l g x) {s t δ : ℝ} (hd : 0 < δ)
    (h : δ < z.maxError f s t) :
    ∃ i, 1 ≤ i ∧ i ≤ g.N+2 ∧ g.t i ∈ Icc s t ∧ δ < ‖z.velocity i-f (g.t i)‖ := by
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup' (s := Finset.range (g.N+2))
    ⟨0,Finset.mem_range.mpr (by omega)⟩
    (fun i => if g.t (i+1) ∈ Icc s t then ‖z.velocity (i+1)-f (g.t (i+1))‖ else 0)
  rw [Run.maxError,he] at h
  split at h
  · exact ⟨i+1,by omega,Finset.mem_range.mp hi,by assumption,h⟩
  · exact False.elim (hd.asymm h)

end CNSAV.Domain
