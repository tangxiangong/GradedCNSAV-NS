import CNSAV.InteriorPullback
import CNSAV.MovingKernel

/-! Strong mass and first derivative limits at the exact interior convolution scale. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ} {hs : strong Ω ≤ bounded Ω}
variable {x y z : Whole Plane} {G H : Whole Tensor} {φ : Plane → ℝ} {f : Plane → Plane}
variable {c t : Plane} {s d : ℝ} {B : Radii Ω}

/-- The manuscript operator applied to the zero extension of a field,
with the same dilation and the same convolution as in the K-functional
proof. Its smoothing radius is the inner radius times d. -/
noncomputable def inwardAt (B : Radii Ω) (d : ℝ) : Velocity Ω →L[ℝ] Velocity Ω :=
  (smoothAt (planeMaps B) d).comp (spread Ω Plane).toContinuousLinearMap

/-- A compactly supported smooth approximant at every positive scale
below one half, even for nonsolenoidal mass data. -/
theorem inward_core (B : Radii Ω) (hd : d ∈ Ioo (0:ℝ) (1/2)) (u : Velocity Ω) :
    inwardAt B d u ∈ core Ω Plane := by
  have hp := mul_pos B.pos hd.1
  have hh := inward_inside B hd hp le_rfl u
  let y := scaleAt B.center (1-d)⁻¹ Plane (spread Ω Plane u)
  change localize Ω Plane (regularize Plane (B.a*d) y) ∈ _
  rw [regularize_eq hp] at hh ⊢
  exact localize_smooth ((scaled_density hp).smoothing y) ((scaled_density hp).mass_ae y) hh

/-- The full family converges in velocity mass, without choosing a
subsequence or a radius depending on the tolerance. -/
theorem inward_limit (B : Radii Ω) (u : Velocity Ω) :
    Tendsto (fun d => inwardAt B d u) (𝓝[>] 0) (𝓝 u) := by
  have h := ((localize Ω Plane).continuous.tendsto _).comp
    (moving_kernel B (whole_pull_limit B u))
  rw [localize_spread] at h
  exact h

/-- In the no-slip energy space the same approximants converge
with their first derivatives, again at the prescribed radius. -/
theorem inward_gradient (B : Radii Ω) (hu : u ∈ dir Ω) :
    Tendsto (fun d => grad Ω (inwardAt B d u)) (𝓝[>] 0) (𝓝 (grad Ω u)) := by
  have h := ((localize Ω Tensor).continuous.tendsto _).comp
    (moving_kernel B (whole_pull_gradient B hu))
  rw [localize_spread] at h
  apply h.congr'
  filter_upwards [inward_eventually] with d hd
  have hp := mul_pos B.pos hd.1
  have hv := (scaleAt_first B.center (inv_pos.mpr
    (show 0 < 1-d by linarith [hd.2])) (spread_first hu).1).1
  let y := scaleAt B.center (1-d)⁻¹ Plane (spread Ω Plane u)
  change localize Ω Tensor (regularize Tensor (B.a*d) (wholeGradient y))=
    grad Ω (localize Ω Plane (regularize Plane (B.a*d) y))
  rw [regularize_eq hp,regularize_eq hp,grad,
    (vectorGradient Ω false).eval (localize_gradient Ω ((scaled_density hp).gradient y).1),
    (scaled_density hp).commute hv]

end CNSAV.Domain
