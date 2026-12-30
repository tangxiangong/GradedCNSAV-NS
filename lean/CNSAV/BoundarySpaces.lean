import CNSAV.EnergySpace
import CNSAV.WeakNormalTrace

/-! Identification of the physical mass and energy spaces and compact approximation in both norms. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}

/-- The Hilbert test space has exactly the physical velocities
with zero trace and zero L² divergence. -/
theorem Energy.mass_iff : u ∈ Set.range (Energy.mass Ω) ↔
    NoSlip u ∧ divergence Ω u=0 := by
  rw [no_slip_iff]
  constructor
  · rintro ⟨a,rfl⟩
    have h := Energy.member a
    exact ⟨h.1,free_div h.1 h.2⟩
  rintro ⟨h,h'⟩
  exact Energy.represent ⟨h,dir_free (trace_density Ω) h h'⟩

/-- Compact smooth solenoidal velocities are dense even in the
homogeneous test norm. Use the same approximation as for the
initial mass trace, now with convergence of the weak gradient. -/
theorem Energy.compact_dense (v : Energy.space Ω) :
    ∃ w : ℕ → Energy.space Ω, (∀ n, Energy.mass Ω (w n) ∈ core Ω Plane) ∧
      Tendsto w atTop (𝓝 v) := by
  obtain ⟨B⟩ := Ω.radii
  obtain ⟨hu,hf⟩ := Energy.member v
  have hi := inward_gradient B hu
  rw [Energy.gradient] at hi
  have ht (n : ℕ) : ∃ z : Energy.space Ω, Energy.mass Ω z ∈ core Ω Plane ∧
      dist z v < radiusSeq n := by
    obtain ⟨d,hd,h⟩ := (inward_eventually.and
      (Metric.tendsto_nhds.mp hi _ (radiusSeq_pos n))).exists
    obtain ⟨hc,hg⟩ := (solenoidal_approximation B hf).1 d hd
    obtain ⟨z,hz⟩ := Energy.represent (u := inwardAt B d _) ⟨(core_strong _ hc).1,hg⟩
    rw [← hz,Energy.gradient] at h
    exact ⟨z,hz.symm ▸ hc,h⟩
  choose w hw he using ht
  refine ⟨w,hw,tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => (he n).le)
    (tendsto_nhds_of_tendsto_nhdsWithin radiusSeq_limit)

/-- Physical interpretations of the continuous mass and energy
spaces, independent of the mesh and the elliptic shift assumptions. -/
structure BoundarySpaces (Ω : Polygon) : Prop where
  /-- Scalar zero extension realizes the H¹ compact closure. -/
  scalar : ∀ q : Scalar Ω, ScalarNoSlip q ↔ q ∈ scalarFirst Ω true
  /-- Velocity zero extension realizes the H¹ compact closure. -/
  velocity : ∀ u : Velocity Ω, NoSlip u ↔ u ∈ dir Ω
  /-- Size of the Green value on a scalar trace lift. -/
  bounded : ∀ u : Velocity Ω, ∀ q : Scalar Ω, ∀ p ∈ scalarFirst Ω false,
    |boundaryPair u q p| ≤ (‖u‖+‖q‖)*(‖p‖+‖gradQ Ω p‖)
  /-- Changing the lift by a zero-trace test preserves the value. -/
  lift : ∀ u : Velocity Ω, ∀ q : Scalar Ω, DivIn Ω.region (rep u) (rep q) →
    ∀ p z : Scalar Ω, ScalarNoSlip (p-z) → boundaryPair u q p=boundaryPair u q z
  /-- The mass condition prescribes divergence and normal flux. -/
  mass : ∀ u : Velocity Ω, u ∈ free Ω ↔ DivIn Ω.region (rep u) (rep (0 : Scalar Ω)) ∧
    ∀ p ∈ scalarFirst Ω false, boundaryPair u 0 p=0
  /-- The zero extension is solenoidal exactly under this condition. -/
  extension : ∀ u, spread Ω Plane u ∈ planeFree ↔ u ∈ free Ω
  /-- Characterization of the test velocities by trace and divergence. -/
  kernel : ∀ u, u ∈ Set.range (Energy.mass Ω) ↔ NoSlip u ∧ divergence Ω u=0
  /-- Strong density of compact solenoidal fields in the test norm. -/
  tests : ∀ v : Energy.space Ω, ∃ w : ℕ → Energy.space Ω,
    (∀ n, Energy.mass Ω (w n) ∈ core Ω Plane) ∧ Tendsto w atTop (𝓝 v)
  /-- Convergence for the precise family of mollified dilates. -/
  smooth : ∀ B : Radii Ω, ∀ u ∈ free Ω,
    (∀ d ∈ Ioo (0:ℝ) (1/2), inwardAt B d u ∈ core Ω Plane ∧ inwardAt B d u ∈ free Ω) ∧
      Tendsto (fun d => inwardAt B d u) (𝓝[>] 0) (𝓝 u)

/-- Obtain all trace and density statements on the given convex polygon. -/
theorem boundary_spaces (Ω : Polygon) : BoundarySpaces Ω :=
  ⟨fun _ => scalar_no_slip_iff,fun _ => no_slip_iff,fun u q p _ => boundary_bound u q p,
    fun _ _ h _ _ => h.boundary_congr,fun _ => free_boundary_iff,
    fun _ => spread_free_iff,fun _ => Energy.mass_iff,Energy.compact_dense,
    fun B _ => solenoidal_approximation B⟩

end CNSAV.Domain
