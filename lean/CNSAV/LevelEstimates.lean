import CNSAV.PhysicalLevel

/-! Mixed and RT approximation in physical coordinates at
one level of an arbitrary refining family. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {A : ℝ} {x y z : Velocity Ω} {K : Velocity Ω →L[ℝ] Velocity Ω}
open Paper
variable {e : Element} {h : ℝ} {n : ℕ} {hs : strong Ω ≤ bounded Ω}
    {mesh : Triangulation Ω n h A} {d : Representation (forms hs)}
    {D : Velocity Ω →L[ℝ] Velocity Ω}
    {G : d.mass →L[ℝ] d.mass →L[ℝ] d.mass} {Z : Seminorm ℝ d.mass}
variable {O : ScalarOps (Velocity Ω) (Scalar Ω)} {S : Sobolev (Velocity Ω)}
    {B : Velocity Ω → ℝ} {r : ℝ} {rad : Radii Ω}
    {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]
    {maps : PlaneMaps R (Velocity Ω) (MatrixField Ω)}

/-- Mesh-independent bound for differentiating the projected
Lipschitz test. -/
noncomputable def testCost (A : ℝ) (z : Velocity Ω) :=
  A*normAt 0 (grad Ω z)+A*(A+projectionCost A)*strongNorm z

/-- Consequences of the mixed projection estimates at a spatial
level. This intermediate result is constructed by `level_estimates`
below. None of the limiting pairings is part of it. -/
structure Level.Estimates (l : Level Ω A e) : Prop where
  /-- The common constant dominates one. -/
  one : 1 ≤ A
  /-- A mesh has positive diameter. -/
  positive : 0 < l.size
  /-- Uniform H¹ stability on constrained no-slip fields. -/
  stable : ∀ z ∈ dir Ω, z ∈ free Ω →
    ‖l.space.identify.symm (l.projectTo z)‖ ≤ (1+projectionCost A)*‖grad Ω z‖
  /-- Strong velocity approximation in both natural norms. -/
  strong : ∀ z ∈ Domain.strong Ω, z ∈ free Ω →
    ‖z-(l.projectTo z:Velocity Ω)‖+l.size*‖grad Ω (z-l.projectTo z)‖ ≤
      projectionCost A*l.size^2*strongNorm z
  /-- RT approximation on continuous solenoidal fields. -/
  rt : ∀ z ∈ Domain.strong Ω, z ∈ free Ω →
    ‖z-l.flux z‖ ≤ A*l.size^2*strongNorm z
  /-- Discrete Laplacian of the projected test. -/
  image : ∀ z ∈ Domain.strong Ω, z ∈ free Ω →
    ‖stokesOperator l.space.identify (l.projectTo z)‖ ≤ imageCost A*strongNorm z
  /-- Projected gradient is essentially bounded. -/
  gradient : ∀ z ∈ core Ω Plane, z ∈ free Ω →
    grad Ω (l.projectTo z) ∈ finiteAt Ω Tensor 0 ∧
      normAt 0 (grad Ω (l.projectTo z)) ≤ testCost A z

/-- All estimates on a given level are obtained from mixed-space
theory and the actual polynomial spaces of the element. -/
theorem level_estimates
    (m : MeshAnalysis d.pair (pressure Ω) O K D (coords Ω) mesh e S B r)
    (p : PolygonAnalysis (forms hs) O S maps rad (core Ω Plane) r A)
    (g : Galerkin (fields hs) (helm Ω) D d.mass.subtypeₗᵢ d.identify G Z)
    (j : TestInterpolation (fields hs) (coords Ω) mesh (core Ω Plane))
    (hd : TraceDensity Ω) :
    Level.Estimates ⟨hs,h,n,mesh,d,m.spaces,D,m.projection,G,Z,g⟩ := by
  refine ⟨m.elliptic.one,m.mixed.pos,?_,?_,?_,?_,?_⟩
  · intro z hz hp
    exact projection_stable m.elliptic m.mixed hz (helm_fixed.mpr hp)
  · intro z hz hp
    exact projection_strong m.elliptic m.mixed hz (helm_fixed.mpr hp)
  · intro z hz hp
    exact (m.projection.approx m.tests m.interpolant hz (helm_fixed.mpr hp)).2
  · intro z hz hp
    exact projection_image m.elliptic m.mixed (green hs hd m.elliptic.one) hz (helm_fixed.mpr hp)
  · intro z hz hp
    exact ⟨(m.finiteGradient (project d.mass.subtypeₗᵢ z) (left_mem_Icc.mpr zero_le_one)).2,
      m.projected_gradient p j hz (helm_fixed.mpr hp)⟩

end CNSAV.Domain
