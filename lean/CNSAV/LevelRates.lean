import CNSAV.PredictedRun
import CNSAV.ComparisonAssembly

/-! The spatial comparison and all temporal conclusions on a physical level from the same external data. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Paper Paper.Partition
variable {κ β A C M r d α G T R ε : ℝ} {e : Element} {B : Radii Ω}
    {l : Level Ω A e} {K : Velocity Ω →L[ℝ] Velocity Ω} {x : Velocity Ω}
    {g : Schedule T α G} {f : ℝ → Velocity Ω}
variable {c : TimeChoice} {hs : strong Ω ≤ bounded Ω}

/-- The spatial error at every positive time, followed by all
temporal and total estimates for every solution on every admissible
grid. The spatial loss only enters D and the powers of h and t. -/
structure Level.RatesAt (l : Level Ω A e) (x : Velocity Ω) (f : ℝ → Velocity Ω)
    (T α G d : ℝ) (c : TimeChoice) (ε D : ℝ) : Prop where
  /-- Comparison of the mixed equation with the continuous velocity. -/
  spatial : ∀ w : MixedPath l x, ∀ s ∈ Ioc 0 T,
    ‖f s-(w.velocity s : Velocity Ω)‖ ≤ D*l.size^(2-2*ε)*s^(-1+ε)
  /-- All seven uniform estimates and the total mass estimate for
  a partition with the first-step power and a common step bound. -/
  partition : ∀ {N : ℕ} {t : ℕ → ℝ} {τ : ℝ}, Partition N t τ α G T →
    ∀ (w : MixedPath l x) {U Y S},
    WeightedTrajectory (N+2) (cutoff N t d) t 1 (1/T) (l.projectTo x)
      l.space.identify l.convection U Y S →
    τ ≤ c.step → Rates l.space.identify l.space.mass.subtypeₗᵢ
      N (cutoff N t d) t (1/T) U S w.velocity f l.size ε c.rates D

/-- Apply the estimates to every original schedule with its actual
maximum time increment and its physical prediction cutoff. -/
theorem Level.RatesAt.fully {D : ℝ} (h : l.RatesAt x f T α G d c ε D)
    (g : Schedule T α G) (w : MixedPath l x) (z : PredictedRun l g x d) :
    g.size ≤ c.step → Rates l.space.identify l.space.mass.subtypeₗᵢ
      g.N (cutoff g.N g.t d) g.t (1/T) z.U z.S w.velocity f l.size ε c.rates D :=
  h.partition g.grid w z.equations

/-- Choose the spatial coefficient once for both mixed elements
and every admissible spatial and temporal mesh, at fixed ε.
The spatial conclusion uses the Bochner comparison and the total
estimate uses the equivalent backward-pairing proof. -/
theorem ClassicalEstimates.rates_at (a : ClassicalEstimates Ω κ r C)
    (b : FamilyBounds B κ β C M A) (hr : r ∈ Ioo (0:ℝ) (1/2))
    (hR : 0 < R) (ex : Exact (fields hs) K (helm Ω) x T R f) (path : Heat K (helm Ω))
    (hd : 0 < d) (hdT : d < T)
    (hc : ∀ {N t τ} (p : Partition N t τ α G T), rateChoice (p.enlarge (le_max_left G 2))
          hd hr (fields hs) (helm Ω) (core Ω Plane) A B.b x=c)
    (he : ε ∈ Ioo (0:ℝ) (1/2)) {Cε : ℝ} (st : StrongBounds Ω ε Cε) :
    ∃ z : SpatialChoice, ∀ (e : Element) (l : Level Ω A e), l.Analysis K r →
      l.Comparison path x f T ε z ∧ l.RatesAt x f T α G d c ε (z.bound ε T) := by
  have fe := st.fields_estimates (trace_density Ω) he
  refine ⟨spatialChoice ex st he hR A r B.b,?_⟩
  intro e l m
  have p := a.polygon b hr l.boundedness
  have gr := green l.boundedness (trace_density Ω) (a.one.trans b.lower)
  have cp := a.comparison b hr ex hR he st m path
  refine ⟨cp,?_,?_⟩
  · intro w s h
    exact cp.bound he ex.motion.cont w h
  · intro N t τ grid w U Y S z
    rw [← hc grid]
    exact total_error m.mesh p l.scheme m.pressure m.tests gr
      (grid.enlarge (le_max_left G 2)) hd hdT ex fe hR he.1 he.2 w.flow z

end CNSAV.Domain
