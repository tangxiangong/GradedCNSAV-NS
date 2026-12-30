import CNSAV.InwardApproximation
import CNSAV.ConcreteSmoothing

/-! The compact core of the zero-extension Sobolev space and density in the solenoidal mass space. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ} {hs : strong Ω ≤ bounded Ω}
variable {x y z : Whole Plane} {G H : Whole Tensor} {φ : Plane → ℝ} {f : Plane → Plane}
variable {c t : Plane} {s d : ℝ} {B : Radii Ω}

/-- A single contraction parameter suffices for both tolerances.
The smoothing radius is exactly the one used in the manuscript. -/
theorem core_approx (B : Radii Ω) (hu : u ∈ dir Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ v ∈ core Ω Plane, dist v u < ε ∧ dist (grad Ω v) (grad Ω u) < ε := by
  obtain ⟨d,hd,hm,hg⟩ := (inward_eventually.and
    ((Metric.tendsto_nhds.mp (inward_limit B u) _ hε).and
      (Metric.tendsto_nhds.mp (inward_gradient B hu) _ hε))).exists
  exact ⟨_,inward_core B hd u,hm,hg⟩

/-- No-slip trace density on each polygon, with convergence of the
actual weak gradient. -/
theorem trace_density (Ω : Polygon) : TraceDensity Ω := by
  obtain ⟨B⟩ := Ω.radii
  intro u hu
  choose v hv he hg using fun n => core_approx B hu (radiusSeq_pos n)
  have h := tendsto_nhds_of_tendsto_nhdsWithin radiusSeq_limit
  exact ⟨v,hv,tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (he n).le) h),
    tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun n => (hg n).le) h)⟩

/-- A solenoidal zero extension gives compact, exactly solenoidal
velocities at every positive scale below one half. -/
theorem inward_free (B : Radii Ω) (hd : d ∈ Ioo (0:ℝ) (1/2))
    (hu : spread Ω Plane u ∈ planeFree) : inwardAt B d u ∈ free Ω := by
  have p := support_rules B (trace_density Ω)
  have h := inward_inside B hd (mul_pos B.pos hd.1) le_rfl u
  exact helm_fixed.mp (p.cut _ (p.commute _ hd _ (p.scale _ hd _ hu)) h)

/-- Equivalence between the full H¹ gradient test on the polygon
and distributional divergence zero on the entire plane. -/
theorem spread_free_iff : spread Ω Plane u ∈ planeFree ↔ u ∈ free Ω := by
  refine ⟨fun h => ?_,fun h => spread_free (helm_fixed.mpr h)⟩
  obtain ⟨B⟩ := Ω.radii
  exact (gradients Ω).isClosed_orthogonal.mem_of_tendsto (inward_limit B u)
    (inward_eventually.mono (fun _ hd => inward_free B hd h))

/-- Smooth approximants at the exact scale of the projection
argument, together with their limit at zero. -/
theorem solenoidal_approximation (B : Radii Ω) (hu : u ∈ free Ω) :
    (∀ d ∈ Ioo (0:ℝ) (1/2), inwardAt B d u ∈ core Ω Plane ∧ inwardAt B d u ∈ free Ω) ∧
      Tendsto (fun d => inwardAt B d u) (𝓝[>] 0) (𝓝 u) :=
  ⟨fun _ hd => ⟨inward_core B hd u,inward_free B hd (spread_free_iff.mpr hu)⟩,inward_limit B u⟩

/-- The projected mass space has a smooth, compactly supported,
solenoidal core for every admissible polygon. -/
theorem solenoidal_density (Ω : Polygon) : TestDense (helm Ω) (core Ω Plane) := by
  obtain ⟨B⟩ := Ω.radii
  intro u hu ε hε
  obtain ⟨hc,hm⟩ := solenoidal_approximation B (helm_fixed.mp hu)
  obtain ⟨d,hd,h⟩ := (inward_eventually.and (Metric.tendsto_nhds.mp hm _ hε)).exists
  refine ⟨_,(hc _ hd).1,helm_fixed.mpr (hc _ hd).2,?_⟩
  rw [← dist_eq_norm,dist_comm]
  exact h.le

end CNSAV.Domain
