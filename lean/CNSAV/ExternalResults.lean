import CNSAV.Literature
import CNSAV.SmoothPotential
import CNSAV.ReferenceExtension
import CNSAV.NavierStokes
import CNSAV.PositiveOrder

/-! Classical inputs to the paper, separated from the estimates for the
projected operators and both discretizations. The norm conventions,
sources and specializations are listed in ExternalInputs.md. -/

namespace CNSAV.Domain
open FEM Spatial Set

variable {Ω : Polygon}

/-- Mesh-independent background theorems. The arguments of every field
are the data of a standard problem. The constants are chosen independently
and can depend on the domain, exponent or reference shape indicated. -/
structure ClassicalResults (Ω : Polygon) : Prop where
  /-- The full Dirichlet solve and H² estimate for scalar mass loads. -/
  poisson : ∃ C, DirichletPoisson Ω C
  /-- Mixed Stokes regularity for arbitrary mass loads, including pressure. -/
  stokes : ∃ C, StokesRegularity Ω C
  /-- Unrestricted interpolation and finite critical embedding on Ω. -/
  interpolation : ∀ r ∈ Ioo (0:ℝ) 1, ∃ C, 1 ≤ C ∧ OrdinaryInterpolation Ω r C
  /-- Ordinary polygonal embedding above first order, without a trace condition. -/
  bounded : ∀ r : ℝ, 0 < r → ∃ C : ℝ, 0 < C ∧ ∀ u ∈ (positiveOrder Ω (1+r)).space,
    u ∈ Domain.bounded Ω ∧ normAt 0 u ≤ C*(positiveOrder Ω (1+r)).size u
  /-- Unrestricted interpolation and Sobolev embedding on the plane. -/
  plane : ∀ r ∈ Ioo (0:ℝ) 1, ∃ C, 1 ≤ C ∧ OrdinaryPlane r C
  /-- Smooth Bessel-potential norm comparison and finite-exponent embedding. -/
  potential : ∀ r ∈ Ioo (0:ℝ) 1, ∃ C, SmoothPotential r C
  /-- The inhomogeneous scalar Leibniz rule on Schwartz functions. -/
  rule : ∀ r ∈ Ioo (0:ℝ) (1/2), ∃ C, GrafakosOh r C
  /-- Subcritical zero extension on the polygon. -/
  extension : ∀ r ∈ Ioo (0:ℝ) (1/2), ∃ C, ZeroExtension Ω r C
  /-- Reference-cell estimates for vector values. -/
  vector : ∀ r ∈ Ioo (0:ℝ) (1/2), ∃ C, ReferenceExtension Plane r C
  /-- Reference-cell estimates for matrix values. -/
  tensor : ∀ r ∈ Ioo (0:ℝ) (1/2), ∃ C, ReferenceExtension Tensor r C
  /-- Two-dimensional interpolation for no-slip velocities at finite exponents. -/
  gagliardo : ∀ t ∈ Ioo (0:ℝ) 1, ∃ C, Gagliardo Ω t C
  /-- Agmon and first-gradient inequalities on the strong Dirichlet space. -/
  strong : ∀ ε ∈ Ioo (0:ℝ) (1/2), ∃ C, StrongBounds Ω ε C
  /-- Classical nodal, scalar and RT approximants on a shape family.
  These concern the local polynomials before any constrained projection. -/
  element : ∀ κ : ℝ, 1 ≤ κ → ∃ C, κ ≤ C ∧ ElementTheory Ω κ C

/-- The single background interface for the manuscript derivation.
The evolution input concerns only the exact two-dimensional problem
for fixed solenoidal mass data. No semidiscrete estimate is included. -/
structure ArticleInputs (Ω : Polygon) : Prop extends ClassicalResults Ω where
  /-- The continuous velocity and its weighted positive-time derivatives. -/
  equation : ContinuousTheory Ω

/-- Instantiate the stationary, interpolation and approximation inputs
using the existing proofs and the three basic references. This separate
reduction can be checked independently of the manuscript derivation. -/
theorem Literature.classical (lit : Literature Ω) : ClassicalResults Ω :=
  ⟨lit.poisson.regularity,lit.stokes.regularity,ordinary_interpolation Ω,
    fun _ hr => positiveOrder_embedding Ω hr,ordinary_plane,
    smooth_potential,lit.rule,fun _ hr => zero_extension Ω hr,
    fun _ hr => reference_extension Plane hr,fun _ hr => reference_extension Tensor hr,
    fun _ ht => Literature.gagliardo Ω ht,Literature.strong Ω,fun _ hκ => Literature.element Ω hκ⟩

end CNSAV.Domain
