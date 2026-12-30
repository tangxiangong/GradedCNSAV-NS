import CNSAV.PolygonInterpolation
import CNSAV.PlaneInterpolation
import CNSAV.StationaryRegularity
import CNSAV.ZeroTraceThreshold
import CNSAV.NodalEstimate
import CNSAV.PressureFirst
import CNSAV.PressureSecond
import CNSAV.RTConstruction

/-! Separate quantifiers for each fixed-domain and whole-plane theorem. See ExternalInputs.md. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ} {hs : strong Ω ≤ bounded Ω}
open Scale
variable {t P : ℝ}
variable {κ ε : ℝ}

/-- The independent literature inputs for a convex polygon.
The two stationary hypotheses assert membership only.
Solvability and the operator norm bounds are derived in the project. -/
structure Literature (Ω : Polygon) : Prop where
  /-- Qualitative scalar Dirichlet regularity on the convex polygon. -/
  poisson : Stationary.ScalarShift Ω
  /-- Qualitative Stokes velocity regularity for a full mass load. -/
  stokes : Stationary.VelocityShift Ω
  /-- Inhomogeneous scalar Kato–Ponce on the Schwartz class. -/
  rule : ∀ r ∈ Ioo (0:ℝ) (1/2), ∃ C, GrafakosOh r C

variable (Ω : Polygon)

/-- The velocity, pressure and canonical flux approximants are
constructed on the given mesh. Their constants are enlarged once,
independently of the number or diameter of the triangles. -/
theorem Literature.element (hκ : 1 ≤ κ) : ∃ C, κ ≤ C ∧ ElementTheory Ω κ C := by
  obtain ⟨I,hi,i⟩ := ordinary_interpolation Ω (1/2) ⟨by norm_num,by norm_num⟩
  obtain ⟨R,hr,r⟩ := Raviart.canonical_family i (zero_le_one.trans hi) κ
  obtain ⟨M,hm,hm',hv,hq⟩ := ((eventually_ge_atTop R).and
    ((eventually_ge_atTop (2:ℝ)).and ((eventually_ge_atTop (14*κ)).and
      (eventually_ge_atTop (AffinePressure.cost Ω))))).exists
  refine ⟨M,hr.trans hm,?_,?_,CanonicalFamily.enlarge r hr (hκ.trans hr) hm⟩
  · intro n h mesh shape
    exact Vertex.interpolation i (zero_le_one.trans hi) shape hv
  · intro n h mesh _
    exact ⟨fun _ => AffinePressure.order_one mesh hq,fun _ => AffinePressure.order_two mesh hm'⟩

/-- Derive the no-slip velocity inequality at any finite index.
The Poincaré constant uses only the diameter of the polygon. -/
theorem Literature.gagliardo (ht : t ∈ Ioo (0:ℝ) 1) : ∃ C, Gagliardo Ω t C := by
  obtain ⟨C,hc,a⟩ := ordinary_interpolation Ω (1-t) ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
  exact ⟨_,a.gagliardo (zero_le_one.trans hc) ht (velocity_poincare Ω)
    (add_nonneg zero_le_one Metric.diam_nonneg)⟩

/-- All field bounds for the nonlinear comparison now follow from
ordinary interpolation. The gradient exponent, Agmon constant and
velocity exponent can be chosen independently of the mesh. -/
theorem Literature.strong (ε : ℝ) (he : ε ∈ Ioo (0:ℝ) (1/2)) :
    ∃ A, StrongBounds Ω ε A := by
  have h : ε ∈ Ioo (0:ℝ) 1 := ⟨he.1,by linarith [he.2]⟩
  obtain ⟨C,hc,i⟩ := ordinary_interpolation Ω (1/2) ⟨by norm_num,by norm_num⟩
  obtain ⟨D,hb,ha⟩ := i.agmon (zero_le_one.trans hc) (trace_density Ω)
  obtain ⟨E,v⟩ := Literature.gagliardo Ω (t := 1-ε) ⟨sub_pos.mpr h.2,sub_lt_self _ h.1⟩
  obtain ⟨F,hf,j⟩ := ordinary_interpolation Ω (1-ε) ⟨sub_pos.mpr h.2,sub_lt_self _ h.1⟩
  obtain ⟨A,h₀,h₁,h₂,h₃⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((eventually_ge_atTop D).and ((eventually_ge_atTop E).and
      (eventually_ge_atTop (2*interpolationCost (1-ε) F))))).exists
  refine ⟨A,h₀,v.enlarge h₂,hb,?_,?_⟩
  · intro x hx
    exact (ha x hx).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)) ((norm_nonneg _).trans (strong_lower _)))
  · intro x hx
    obtain ⟨hm,hg⟩ := j.gradient (zero_le_one.trans hf) h hx
    have hh := (norm_nonneg x).trans (strong_lower x)
    exact ⟨hm,hg.trans (by gcongr)⟩

end CNSAV.Domain
