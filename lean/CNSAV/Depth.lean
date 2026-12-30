import CNSAV.SegmentIntegral
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! The distance to the complement capped at the fixed inner radius, and its concavity along the contraction toward the inner center. -/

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

/-- Boundary distance truncated at the inner radius. -/
noncomputable def depth (B : Radii Ω) (x : Plane) := min (infDist x Ω.regionᶜ) B.a

/-- Nonnegativity everywhere. -/
theorem depth_nonneg (B : Radii Ω) (x : Plane) : 0 ≤ depth B x :=
  le_min infDist_nonneg B.pos.le

/-- Upper bound by the interior radius. -/
theorem depth_le (B : Radii Ω) (x : Plane) : depth B x ≤ B.a := min_le_right _ _

/-- The truncated distance is continuous on the whole plane. -/
theorem depth_cont (B : Radii Ω) : Continuous (depth B) :=
  (continuous_infDist_pt _).min continuous_const

/-- The Lipschitz constant of the truncated distance is one. -/
theorem depth_lip (B : Radii Ω) (x y : Plane) :
    depth B x-depth B y ≤ dist x y := by
  rw [sub_le_iff_le_add,depth,depth]
  rcases le_total (infDist y Ω.regionᶜ) B.a with hy|hy
  · rw [min_eq_left hy,add_comm]
    exact (min_le_left _ _).trans infDist_le_infDist_add_dist
  rw [min_eq_right hy]
  exact (min_le_right _ _).trans (le_add_of_nonneg_left dist_nonneg)

/-- The function vanishes outside the polygon. -/
theorem depth_zero (B : Radii Ω) (hx : x ∉ Ω.region) : depth B x=0 := by
  rw [depth,infDist_zero_of_mem (show x ∈ Ω.regionᶜ from hx),min_eq_left B.pos.le]

/-- Every point of positive depth belongs to the open domain. -/
theorem inside (hx : 0 < depth B x) : x ∈ Ω.region := by
  by_contra h
  exact hx.ne' (depth_zero B h)

/-- The inner center and the point used to bound the complement distance. -/
theorem center_mem (B : Radii Ω) : B.center ∈ Ω.region :=
  B.inside (mem_ball_self (by linarith only [B.pos]))

/-- The complement is nonempty by the bounded outer radius. -/
theorem exterior (B : Radii Ω) : Ω.regionᶜ.Nonempty := by
  refine ⟨B.center+B.b • axis 0,?_⟩
  intro h
  have hm := B.outside h
  simp [mem_ball,dist_eq_norm,norm_smul,Real.norm_of_nonneg B.outer.le,axis] at hm

/-- A displacement of length strictly below one, scaled by the depth
at x, stays in the domain. -/
theorem move (B : Radii Ω) (hx : x ∈ Ω.region) (hy : ‖y‖ < 1) :
    x+depth B x • y ∈ Ω.region := by
  rcases (depth_nonneg B x).eq_or_lt with he|he
  · simpa [← he] using hx
  apply ball_infDist_compl_subset
  rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg he.le]
  exact (mul_lt_of_lt_one_right he hy).trans_le (min_le_left _ _)

/-- The contraction carries a ball of radius d into a ball of radius
at least t d + (1-t) a. This gives the required radial concavity. -/
theorem radial (B : Radii Ω) (hx : x ∈ Ω.region) (ht : t ∈ Ioc (0:ℝ) 1) :
    t*depth B x+(1-t)*B.a ≤ depth B (zoom B.center t x) := by
  have h₀ := ht.1.le
  have h₁ := sub_nonneg.mpr ht.2
  apply le_min
  · by_contra! h
    obtain ⟨z,hz,hd⟩ := (infDist_lt_iff (exterior B)).mp h
    let r := t*depth B x+(1-t)*B.a
    let y := r⁻¹ • (z-zoom B.center t x)
    have hr : 0 < r := dist_nonneg.trans_lt hd
    have hy : ‖y‖ < 1 := by
      rw [show y=r⁻¹ • (z-zoom B.center t x) from rfl,norm_smul,
        Real.norm_of_nonneg (by positivity),inv_mul_lt_iff₀ hr,mul_one,← dist_eq_norm,dist_comm]
      exact hd
    have hc : B.center+B.a • y ∈ Ω.region := by
      apply B.inside
      rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg B.pos.le]
      linarith only [mul_lt_of_lt_one_right B.pos hy,B.pos]
    have he : t • (x+depth B x • y)+(1-t) • (B.center+B.a • y)=z := by
      calc
        _ = zoom B.center t x+r • y := by unfold zoom r; module
        _ = _ := by rw [show y=r⁻¹ • (z-zoom B.center t x) from rfl,
          smul_inv_smul₀ hr.ne',add_sub_cancel]
    exact hz (he ▸ Ω.convex (move B hx hy) hc h₀ h₁ (by ring))
  · linarith only [mul_le_mul_of_nonneg_left (depth_le B x) h₀]

end Conjugacy

end CNSAV.Domain
