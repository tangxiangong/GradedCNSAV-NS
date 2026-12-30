import CNSAV.FormEntries

/-! Quadrature forms for the stream solve, skew convection and the full pressure-velocity equations. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter Paper
open scoped ContDiff RealInnerProductSpace Topology ENNReal

variable {Ω : Polygon} {A : ℝ} {e : Element} {l : Level Ω A e}

namespace Assembly
variable (a : Assembly l) {q : StreamSpace l} {i j n N : ℕ} {t : ℕ → ℝ}
    {x y z : l.space.mass} {u f : Velocity Ω} {p : Scalar Ω}
    {T d k c θ γ β : ℝ} {U Y : ℕ → l.space.mass} {S : ℕ → ℝ}

/-- The finite scalar stiffness equations with right side computed
from the discrete advecting velocity. -/
def Stream (x : l.space.mass) (q : StreamSpace l) :=
  ∀ s, a.poisson q s=a.streamLoad (trialTest l x) s

/-- Solving the assembled system produces the RT projection used
in the estimates. Every test stream is represented. -/
theorem stream_iff (x : l.space.mass) (q : StreamSpace l) :
    a.Stream x q ↔ l.StreamSolve x q := by
  have eq (s : StreamSpace l) : a.poisson q s=a.streamLoad (trialTest l x) s ↔
      ⟪gradQ Ω q,gradQ Ω s⟫=⟪(x : Velocity Ω),rotation Ω (gradQ Ω s)⟫ := by
    obtain ⟨_,_,_,_,hs,hq⟩ := a.entries (trialTest l x) (trialTest l x) 0 q s
    have h := (a.entries (trialTest l x) (trialTest l x) 0 s q).2.2.2.2.1
    rw [hq,h,real_inner_comm (rotation Ω (gradQ Ω s))]
    rfl
  exact ⟨fun h => ⟨q.prop,fun r hr => (eq ⟨r,hr⟩).mp (h _)⟩,
    fun h s => (eq s).mpr (h.2 s s.prop)⟩

/-- Antisymmetric advective form used in both equations. -/
noncomputable def load (q : StreamSpace l) (y : l.space.mass) (v : l.space.pair.vel) :=
  (a.transport (trialTest l y) v q-a.transport v (trialTest l y) q)/2

/-- Antisymmetrization preserves the load against every velocity test. -/
theorem load_eq (h : a.Stream x q) (y : l.space.mass) (v : l.space.pair.vel) :
    a.load q y v=⟪l.transport q y,(v : Velocity Ω)⟫ := by
  rw [load,(a.entries (trialTest l y) v 0 q q).2.2.2.1,
    (a.entries v (trialTest l y) 0 q q).2.2.2.1]
  exact ((a.stream_iff x q).mp h).skew y v v.prop

/-- Mixed system with the sign of the specified functional on the left.
The stream argument is not needed for the initial mass problem. -/
def Tested (k : ℝ) (x y : l.space.mass) (b : l.space.pair.vel → ℝ) (p : Scalar Ω) :=
  ∃ hp : p ∈ l.space.pair.pres, ∀ v,
    a.mass (trialTest l x) v+k*a.stiffness (trialTest l y) v+b v=
      a.divergenceEntry v ⟨p,hp⟩

/-- Recover the full physical equation from any correctly assembled
functional. A stream is obtained at zero simply to evaluate the
entries independent of the advector. -/
theorem tested_iff {b : l.space.pair.vel → ℝ} (hb : ∀ v, b v=⟪f,(v : Velocity Ω)⟫)
    (k : ℝ) (x y : l.space.mass) (p : Scalar Ω) :
    a.Tested k x y b p ↔ l.space.pair.Balance k x y f p := by
  obtain ⟨r,hr,_⟩ := l.unique_stream 0
  let s : StreamSpace l := ⟨r,hr.1⟩
  have eq (hp : p ∈ l.space.pair.pres) (v : l.space.pair.vel) :
      a.mass (trialTest l x) v+k*a.stiffness (trialTest l y) v+b v=
        a.divergenceEntry v ⟨p,hp⟩ ↔
      ⟪(x : Velocity Ω),(v : Velocity Ω)⟫+k*⟪grad Ω y,grad Ω v⟫+⟪f,(v : Velocity Ω)⟫=
        ⟪p,divergence Ω v⟫ := by
    rw [(a.entries (trialTest l x) v 0 s s).1,(a.entries (trialTest l y) v 0 s s).2.1,
      hb,(a.entries v v ⟨p,hp⟩ s s).2.2.1]
    rfl
  constructor
  · rintro ⟨hp,h⟩
    exact ⟨hp,fun v hv => (eq hp ⟨v,hv⟩).mp (h _)⟩
  · rintro ⟨hp,h⟩
    exact ⟨hp,fun v => (eq hp v).mpr (h v v.prop)⟩

end Assembly

end CNSAV.Experiment
