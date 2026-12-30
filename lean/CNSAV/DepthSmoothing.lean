import CNSAV.DepthDerivative
import CNSAV.ProbabilityKernel

/-! A smooth, interior approximation to the truncated boundary distance, preserving the unit Lipschitz bound. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {x y z c : Plane} {φ : Plane → ℝ} {f : Plane → Plane}
    {s t a C : ℝ} {p q : Scalar Ω} {u v : Velocity Ω} {B : Radii Ω}
variable {w z₀ : Scalar Ω} {i j : Fin 2} {ψ : Plane → ℝ}
    {R M D L K t₀ b d r : ℝ} {X Y : Whole ℝ} {S : Set Plane}
namespace Conjugacy
variable {k : Plane → ℝ}

/-- The positive part of the distance after removing a two-radius strip. -/
noncomputable def cut (B : Radii Ω) (r : ℝ) (x : Plane) := max (depth B x-2*r) 0

/-- Smooth the interior cutoff using a kernel supported at scale r. -/
noncomputable def smooth (B : Radii Ω) (r : ℝ) (k : Plane → ℝ) :=
  MeasureTheory.convolution k (cut B r) (ContinuousLinearMap.lsmul ℝ ℝ) volume

/-- Pointwise average formula. -/
theorem average (B : Radii Ω) (r : ℝ) (k : Plane → ℝ) (x : Plane) :
    smooth B r k x=∫ z, k z*cut B r (x-z) := convolution_lsmul

/-- Continuity before smoothing, including across the artificial interior boundary. -/
theorem cut_cont (B : Radii Ω) (r : ℝ) : Continuous (cut B r) :=
  ((depth_cont B).sub continuous_const).max continuous_const

/-- The averaging integral is finite at every point. -/
theorem finite (B : Radii Ω) (hk : Mollifier r k) (x : Plane) :
    Integrable (fun z => k z*cut B r (x-z)) :=
  hk.compact.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
    hk.smooth.continuous (cut_cont B r).locallyIntegrable x

/-- Every value in the average stays between depth minus three radii
and depth itself. -/
theorem bounds (B : Radii Ω) (hk : Mollifier r k) (hr : 0 < r) (x : Plane) :
    smooth B r k x ∈ Icc (max (depth B x-3*r) 0) (depth B x) := by
  have hm (z : Plane) (hz : k z ≠ 0) : cut B r (x-z) ∈ Icc (max (depth B x-3*r) 0) (depth B x) := by
    have hd := hk.radius z hz
    have h₀ := depth_lip B x (x-z)
    have h₁ := depth_lip B (x-z) x
    rw [dist_comm] at h₁
    rw [dist_eq_norm,sub_sub_cancel] at h₀ h₁
    exact ⟨max_le_max (by linarith only [hd,h₀]) le_rfl,
      max_le (by linarith only [hd,h₁,hr]) (depth_nonneg B x)⟩
  rw [average]
  constructor
  · have h := integral_mono (hk.integrable.mul_const (max (depth B x-3*r) 0)) (finite B hk x)
      (fun z => by
        by_cases hz : k z=0
        · simp [hz]
        exact mul_le_mul_of_nonneg_left (hm z hz).1 (hk.positive z))
    rwa [integral_mul_const,hk.unit,one_mul] at h
  · have h := integral_mono (finite B hk x) (hk.integrable.mul_const (depth B x))
      (fun z => by
        by_cases hz : k z=0
        · simp [hz]
        exact mul_le_mul_of_nonneg_left (hm z hz).2 (hk.positive z))
    rwa [integral_mul_const,hk.unit,one_mul] at h

/-- Differences of the smoothed distance never exceed the displacement. -/
theorem smooth_difference (B : Radii Ω) (hk : Mollifier r k) (x y : Plane) :
    smooth B r k x-smooth B r k y ≤ dist x y := by
  have hm (z) : cut B r (x-z)-cut B r (y-z) ≤ dist x y := by
    have hd := depth_lip B (x-z) (y-z)
    rw [dist_sub_right] at hd
    rw [cut,cut,sub_le_iff_le_add]
    refine max_le ?_ (add_nonneg dist_nonneg (le_max_right _ _))
    linarith only [hd,le_max_left (depth B (y-z)-2*r) 0]
  have hi := integral_mono ((finite B hk x).sub (finite B hk y))
    (hk.integrable.mul_const (dist x y)) (fun z => by
      rw [Pi.sub_apply,← mul_sub]
      exact mul_le_mul_of_nonneg_left (hm z) (hk.positive z))
  simp only [Pi.sub_apply] at hi
  rw [integral_sub (finite B hk x) (finite B hk y),integral_mul_const,hk.unit,one_mul] at hi
  rw [average,average]
  exact hi

end Conjugacy

end CNSAV.Domain
