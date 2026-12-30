import CNSAV.ApproximateIdentity

/-! Strong continuity of the convolution with a varying input and the prescribed inward radius. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ} {hs : strong Ω ≤ bounded Ω}
variable {x y z : Whole Plane} {G H : Whole Tensor} {φ : Plane → ℝ} {f : Plane → Plane}
variable {c t : Plane} {s d : ℝ} {B : Radii Ω}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X : ℝ → Whole E} {Y : Whole E}

/-- At a vanishing dilation parameter, the prescribed convolution
radius tends to zero from the right. -/
theorem inner_radius_limit (B : Radii Ω) :
    Tendsto (fun d => B.a*d) (𝓝[>] 0) (𝓝[>] 0) := by
  have hi : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hi.const_mul B.a,?_⟩
  filter_upwards [self_mem_nhdsWithin] with d hd
  exact mul_pos B.pos hd

/-- A moving mass input may be smoothed at exactly the radius
determined by the inner ball and the contraction parameter. -/
theorem moving_kernel [CompleteSpace E] (B : Radii Ω)
    (h : Tendsto X (𝓝[>] 0) (𝓝 Y)) :
    Tendsto (fun d => regularize E (B.a*d) (X d)) (𝓝[>] 0) (𝓝 Y) := by
  have hy := (regularize_limit Y).comp (inner_radius_limit B)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [self_mem_nhdsWithin,Metric.tendsto_nhds.mp h _ (half_pos hε),
    Metric.tendsto_nhds.mp hy _ (half_pos hε)] with d hd hx hm
  refine (dist_triangle _ (regularize E (B.a*d) Y) _).trans_lt
    ((add_lt_add ?_ hm).trans_eq (add_halves _))
  rw [dist_eq_norm,← map_sub,regularize_eq (mul_pos B.pos hd)]
  rw [dist_eq_norm] at hx
  exact ((scaled_density (mul_pos B.pos hd)).contraction _).trans_lt hx

end CNSAV.Domain
