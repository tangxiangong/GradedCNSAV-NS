import CNSAV.MidpointSamples
import CNSAV.EndpointAlgorithm
import CNSAV.LevelRates

/-! Reference solves in the same physical space with their own two starts and an independently evaluated cutoff. -/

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
variable {a H : ℝ} {L : ℕ}

/-- Endpoint solution on the L-fold subdivision of g. This record
contains the physical equations alone, with no accuracy conditions. -/
structure Subrun (l : Level Ω A e) (g : Schedule T α G) (L : ℕ)
    (x : Velocity Ω) (d : ℝ) where
  /-- Velocity endpoints. -/
  U : ℕ → l.space.mass
  /-- The predicted or extrapolated second factor. -/
  P : ℕ → l.space.mass
  /-- Exponential scalar endpoints. -/
  S : ℕ → ℝ
  /-- Physical mixed system with the subdivision's own switch. -/
  mixed : l.EndpointScheme (L*(g.N+2)) (g.subCut L d) (subTime g.t L) T x U P S

/-- The reference solves always exist. Their velocity, predictor
and scalar are determined at all computed indices. -/
theorem Level.Algorithm.subrun (b : l.Algorithm T x) (g : Schedule T α G)
    (d : ℝ) (hL : 0 < L) :
    Nonempty (Subrun l g L x d) ∧
    ∀ y z : Subrun l g L x d, (∀ i ≤ L*(g.N+2), y.U i=z.U i ∧ y.S i=z.S i) ∧
      ∀ i < L*(g.N+2), y.P i=z.P i := by
  have hp := (g.subpartition hL d).2.1
  obtain ⟨U,P,S,w⟩ := b.exists_run hp
  exact ⟨⟨U,P,S,w⟩,fun y z => b.unique hp _ _ _ _ _ _ y.mixed z.mixed⟩

/-- The reference solution satisfies all convergence bounds with
the same threshold whenever the grading constant covers the subdivision.
The step test is made on the original schedule only. -/
theorem Subrun.rates (y : Subrun l g L x d) (hL : 0 < L) (b : l.Algorithm T x)
    (h : l.RatesAt x f T α H d c ε D) (hG : subBound G T α L ≤ H)
    (w : MixedPath l x) (small : g.size ≤ c.step) :
    Rates l.space.identify l.space.mass.subtypeₗᵢ (L*(g.N+2)-2) (g.subCut L d)
      (subTime g.t L) (1/T) y.U y.S w.velocity f l.size ε c.rates D := by
  have z := (b.equivalent (g.subpartition hL d).2.1 _ _ _).mp y.mixed
  refine h.partition ((g.reference_grid hL).enlarge hG) w (Y := y.P) ?_
    ((g.subscale_bounds hL).2.trans small)
  rw [Nat.sub_add_cancel (g.subcount hL).le]
  exact z

end CNSAV.Domain
