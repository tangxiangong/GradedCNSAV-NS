import CNSAV.EndpointScheme

/-! Two-way equivalence of the mixed endpoint algorithm and the projected weighted CN–SAV equations. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Paper Paper.Partition
variable {κ β A C M r d α G T R ε : ℝ} {e : Element} {B : Radii Ω}
    {l : Level Ω A e} {K : Velocity Ω →L[ℝ] Velocity Ω} {x : Velocity Ω}
    {g : Schedule T α G} {f : ℝ → Velocity Ω}
variable {N i n j : ℕ} {t : ℕ → ℝ} {U Y : ℕ → l.space.mass} {S : ℕ → ℝ}
    {q : Scalar Ω} {v : Velocity Ω} {a w : l.space.mass} {p b : Scalar Ω}

/-- Every mixed computation solves the weighted projected equations.
No pressure stability or small-step condition is required in this direction. -/
theorem Level.EndpointScheme.projected (s : l.EndpointScheme N j t T x U Y S)
    (ht : 0 < T) (h : PositivePartition N j t) :
    WeightedTrajectory N j t 1 (1/T) (l.projectTo x) l.space.identify l.convection U Y S := by
  refine ⟨h.two,h.last,h.zero,h.inc,?_,s.scalar,l.skew,?_,s.tail,?_⟩
  · obtain ⟨p,hp⟩ := s.initial
    have he := hp.projected
    rw [zero_smul,add_zero,map_neg,← sub_eq_add_neg,sub_eq_zero] at he
    exact he
  · intro n hn
    have hi := hn.trans_le h.last
    obtain ⟨q,a,w,p,b,hq,hs⟩ := s.advance n hi
    have hp : project l.space.mass.subtypeₗᵢ (l.transport q (Y n))=
        convectionLoad l.convection t U Y n := Level.StreamSolve.project (l := l) (u := history t U n) hq (Y n)
    exact hs.projected_predictor (h.weights hi).1 hn hp
  · intro n hn
    obtain ⟨q,a,w,p,b,hq,hs⟩ := s.advance n hn
    obtain ⟨hv,hz⟩ := h.weights hn
    have hk := sub_pos.mpr (h.inc _ hn)
    rw [step_iff_stage hv hz]
    have hp : project l.space.mass.subtypeₗᵢ (l.transport q (Y n))=
        convectionLoad l.convection t U Y n := Level.StreamSolve.project (l := l) (u := history t U n) hq (Y n)
    exact hs.projected_system hv hk (mul_pos hz hk) (one_div_pos.mpr ht).le hp

/-- Conversely a projected solution supplies all the mixed responses,
with a unique pressure normalization from the mesh inf-sup bound. -/
theorem Level.endpoint_iff (st : Stable l.space.pair A) (ht : 0 < T)
    (h : PositivePartition N j t) :
    l.EndpointScheme N j t T x U Y S ↔
      WeightedTrajectory N j t 1 (1/T) (l.projectTo x)
        l.space.identify l.convection U Y S := by
  refine ⟨fun s => s.projected ht h,fun z => ⟨?_,z.scalarInitial,z.extrapolate,?_⟩⟩
  · rw [z.initial]
    exact (Pair.initial_balance st x).exists
  · intro n hn
    obtain ⟨q,hq⟩ := (l.unique_stream (history t U n : l.space.mass)).exists
    have hp : project l.space.mass.subtypeₗᵢ (l.transport q (Y n))=
        convectionLoad l.convection t U Y n := Level.StreamSolve.project (l := l) (u := history t U n) hq (Y n)
    obtain ⟨a,w,p,b,hs⟩ := Pair.endpoint_rule st z (one_div_pos.mpr ht).le hn hp
    exact ⟨q,a,w,p,b,hq,hs⟩

/-- Existence of endpoint solves on every positive partition,
also for reference subdivisions that need no grading theorem. -/
theorem Level.endpoints (st : Stable l.space.pair A) (ht : 0 < T)
    (h : PositivePartition N j t) (x : Velocity Ω) :
    ∃ U Y S, l.EndpointScheme N j t T x U Y S := by
  obtain ⟨U,Y,S,s⟩ := exists_trajectory l.space.identify l.convection l.skew
    (l.projectTo x) zero_le_one (one_div_pos.mpr ht).le h.two h.last h.zero h.inc
  exact ⟨U,Y,S,(Level.endpoint_iff st ht h).mpr s⟩

/-- Pass an endpoint implementation result directly to the rate
theorems without any further equations or approximation hypotheses. -/
def Level.EndpointScheme.run (s : l.EndpointScheme (g.N+2) (cutoff g.N g.t d) g.t T x U Y S) :
    PredictedRun l g x d :=
  ⟨U,Y,S,s.projected g.grid.final_pos (g.mask d).1⟩

end CNSAV.Domain
