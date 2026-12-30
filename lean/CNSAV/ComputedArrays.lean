import CNSAV.FittedStudy

/-! A single numerical trajectory given only by the assembled equations, with arbitrary interior rules of the indicated orders. -/

namespace CNSAV.Experiment
open FEM Domain Set Filter Paper Paper.Partition
open scoped RealInnerProductSpace Topology

variable {A β α d p : ℝ} {k m n i : ℕ} {e : Element} {l : Level box A e}
variable {G ε : ℝ} {f : ℝ → Velocity box} {c : TimeChoice} {z : Datum}
    {D : Ioo (0:ℝ) (1/2) → SpatialChoice} {g s : Schedule 1 α G}
variable {h : FittedStudy l k z f α G d c D} {a : Assembly l} {r : Rules (dyadic k) z.order}
    {N j L : ℕ} {t : ℕ → ℝ}

/-- Finite-sum endpoint equations including the actually truncated
initial input. The time nodes can be the trial or a reference mesh. -/
structure Arrays (h : FittedStudy l k z f α G d c D) (a : Assembly l)
    (r : Rules (dyadic k) z.order) (N j : ℕ) (t : ℕ → ℝ) where
  /-- Velocity endpoints with the divergence constraint. -/
  U : ℕ → l.space.mass
  /-- Oseen predictions followed by the second extrapolated factors. -/
  Y : ℕ → l.space.mass
  /-- Exponential scalar values. -/
  S : ℕ → ℝ
  /-- Equations with the finite load vector only. -/
  equations : a.System N j t 1 (z.load h.data.mesh r) U Y S

/-- Exact well-posedness of the assembled equations on any
strictly increasing partition with the two starts. -/
theorem FittedStudy.computation (h : FittedStudy l k z f α G d c D)
    (a : Assembly l) (r : Rules (dyadic k) z.order) (ht : PositivePartition N j t) :
    Nonempty (Arrays h a r N j t) ∧ ∀ u v : Arrays h a r N j t,
      (∀ i ≤ N, u.U i=v.U i ∧ u.S i=v.S i) ∧ ∀ i < N, u.Y i=v.Y i := by
  obtain ⟨U,Y,S,w⟩ := h.algorithm.exists_run ht
  have eq := z.load_eq h.fitted h.data.mesh r
  exact ⟨⟨U,Y,S,(a.system_iff eq).mpr w⟩,fun u v =>
    h.algorithm.unique ht _ _ _ _ _ _ ((a.system_iff eq).mp u.equations)
      ((a.system_iff eq).mp v.equations)⟩

/-- The trial equations at their actual switch. -/
abbrev MainArrays (h : FittedStudy l k z f α G d c D) (a : Assembly l)
    (r : Rules (dyadic k) z.order) (g : Schedule 1 α G) :=
  Arrays h a r (g.N+2) (cutoff g.N g.t d) g.t

/-- The reference equations with L subdivisions per trial step. -/
abbrev FineArrays (h : FittedStudy l k z f α G d c D) (a : Assembly l)
    (r : Rules (dyadic k) z.order) (g : Schedule 1 α G) (L : ℕ) :=
  Arrays h a r (L*(g.N+2)) (g.subCut L d) (subTime g.t L)

/-- Identify a main assembled solution with a predicted solution
without any prerequisite error estimate. -/
def Arrays.mainRun (g : Schedule 1 α G) (u : MainArrays h a r g) :
    PredictedRun l g z.velocity d :=
  ⟨u.U,u.Y,u.S,(z.assembled h.fitted h.data.mesh r a h.algorithm (g.mask d).1).mp u.equations⟩

/-- Identify a reference solution with the physical substep system. -/
def Arrays.fineRun (g : Schedule 1 α G) (L : ℕ) (u : FineArrays h a r g L) :
    Subrun l g L z.velocity d :=
  ⟨u.U,u.Y,u.S,(a.system_iff (z.load_eq h.fitted h.data.mesh r)).mp u.equations⟩

/-- The same matrices and the same finite input rule may be used
for all the trial and reference solves. -/
theorem FittedStudy.arrays (h : FittedStudy l k z f α G d c D)
    (a : Assembly l) (r : Rules (dyadic k) z.order) (g : Schedule 1 α G) :
    Nonempty (MainArrays h a r g) ∧ ∀ L : ℕ, 0 < L → Nonempty (FineArrays h a r g L) :=
  ⟨(h.computation a r (g.mask d).1).1,
    fun _ hL => (h.computation a r (g.subpartition hL d).2.1).1⟩

end CNSAV.Experiment
