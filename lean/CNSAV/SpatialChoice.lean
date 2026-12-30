import CNSAV.PhysicalVolterra
import CNSAV.VolterraClosure

/-! Uniform spatial parameters and the integrated comparison for the physical Galerkin trajectory. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Paper Paper.Partition
variable {κ β A C M r d α G T R ε : ℝ} {e : Element} {B : Radii Ω}
    {l : Level Ω A e} {K : Velocity Ω →L[ℝ] Velocity Ω} {x : Velocity Ω}
variable {a : Heat K (helm Ω)} {t s : ℝ} {f : ℝ → Velocity Ω} {w : MixedPath l x}
    {hs : strong Ω ≤ bounded Ω}

/-- Three spatial constants fixed before choosing a mesh or element. -/
structure SpatialChoice where
  /-- Stokes, Hölder and consistency coefficient. -/
  field : ℝ
  /-- Bound for the two solutions separately. -/
  pair : ℝ
  /-- Initial time interval for absorbing the nonlinear coefficient. -/
  start : ℝ

/-- Common constant resulting from the nonlinear Volterra closure. -/
noncomputable def SpatialChoice.bound (z : SpatialChoice) (ε T : ℝ) :=
  spaceCost (ε/2) (comparisonFactor ε z.field z.pair) z.start T

/-- The operator, Bochner integral and scalar Volterra conclusions
on one mesh, all at the exact same spatial coefficients. -/
structure Level.Comparison (l : Level Ω A e) (a : Heat K (helm Ω))
    (x : Velocity Ω) (f : ℝ → Velocity Ω) (T ε : ℝ) (z : SpatialChoice) : Prop where
  /-- The mesh has positive diameter. -/
  positive : 0 < l.size
  /-- Positive common initial time. -/
  start : 0 < z.start
  /-- The three operator estimates. -/
  linear : l.Linear a ε z.field
  /-- Separate weighted estimates, before taking the difference. -/
  separate : ∀ w : MixedPath l x, w.Separate f z.pair T
  /-- The actual best approximation and its interpolated RT bound. -/
  consistency : ∀ s ∈ Ioc 0 T,
    let d := min ‖f s‖ (z.field*l.size^2*strongNorm (f s))
    ‖f s-l.flux (f s)‖ ≤ d ∧ d ≤ Spatial.fluxCost z.field z.pair*layer ε l.size s
  /-- The finite exponent weight is bounded, with uniform initial smallness. -/
  weight : ∀ w : MixedPath l x, ∀ s ∈ Ioc 0 T,
    0 ≤ w.weight f ε s ∧ w.weight f ε s ≤ comparisonFactor ε z.field z.pair ∧
    (s ≤ z.start → w.weight f ε s ≤ smallLevel (ε/2) (comparisonFactor ε z.field z.pair))
  /-- Actual two-integral identity with both integrands Bochner integrable. -/
  integral : ∀ w : MixedPath l x, ∀ t ∈ Ioc 0 T, w.Duhamel a f t
  /-- Integral bound in physical coordinates. -/
  volterra : ∀ w : MixedPath l x, ∀ t ∈ Ioc 0 T,
    Volterra (ε/2) (comparisonFactor ε z.field z.pair) (l.size^(2-2*ε)) (w.weight f ε)
      (fun s => ‖f s-w.velocity s‖) t

/-- Apply damping and the common real maximum argument to the actual
Bochner integral inequality. The terminal time is arbitrary. -/
theorem Level.Comparison.bound {z : SpatialChoice} (c : l.Comparison a x f T ε z)
    (he : ε ∈ Ioo (0:ℝ) (1/2)) (hc : ContinuousOn f (Icc 0 T))
    (w : MixedPath l x) (ht : t ∈ Ioc 0 T) :
    ‖f t-w.velocity t‖ ≤ z.bound ε T*l.size^(2-2*ε)*t^(-1+ε) := by
  have hw : Continuous (fun s => (w.velocity s : Velocity Ω)) :=
    continuous_subtype_val.comp w.flow.cont
  have hk := zero_lt_one.trans_le (comparison_bounds ε z.field z.pair).1.1
  have h := close_volterra (half_pos he.1) (by linarith [he.2]) hk c.start
    (Real.rpow_nonneg c.positive.le (2-2*ε)) (ht.1.trans_le ht.2)
    (hc.sub hw.continuousOn).norm (c.weight w) (c.volterra w) ht
  rw [show 2*(ε/2)-1= -1+ε by ring] at h
  exact h

/-- Evaluate all coefficients using ordinary continuum estimates
and the fixed approximation modulus, before choosing the level. -/
noncomputable def spatialChoice (ex : Exact (fields hs) K (helm Ω) x T R f)
    (st : StrongBounds Ω ε C) (he : ε ∈ Ioo (0:ℝ) (1/2)) (hR : 0 < R) (A r b : ℝ) :
    SpatialChoice where
  field := stationaryCost A C
  pair := pairBound (stationaryCost A C) (meshCost r A b) ‖x‖ R
  start := ex.splitTime (spatial_fields (A := A) (st.fields_estimates (trace_density Ω) he))
    hR he.1 (meshCost r A b) (modulus (fields hs) (helm Ω) (core Ω Plane) A r b x)

end CNSAV.Domain
