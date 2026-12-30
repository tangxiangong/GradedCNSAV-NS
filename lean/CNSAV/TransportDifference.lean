import CNSAV.WeakConvection

/-! Difference identities for every slot of the integrable weak trilinear form. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {T U A C s t r α β : ℝ} {x y u v w z : Velocity Ω}
    {f g : ℝ → Velocity Ω}
namespace Energy
variable (a : Gagliardo Ω (1/2) C)

include a

/-- Linearity in the advector on the no-slip space. -/
theorem left_sub (hu : u ∈ dir Ω) (hv : v ∈ dir Ω) (x : Velocity Ω) (hw : w ∈ dir Ω) :
    transport (u-v) x w=transport u x w-transport v x w := by
  unfold transport
  rw [← integral_sub (integrable a hu x hw) (integrable a hv x hw)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub u v] with z hz
  rw [hz,Pi.sub_apply,map_sub,ContinuousLinearMap.sub_apply,inner_sub_left]

/-- The middle slot is linear through the weak gradient. -/
theorem middle_sub (hu : u ∈ dir Ω) (x y : Velocity Ω) (hw : w ∈ dir Ω) :
    transport u (x-y) w=transport u x w-transport u y w := by
  unfold transport
  rw [← integral_sub (integrable a hu x hw) (integrable a hu y hw),map_sub]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (grad Ω x) (grad Ω y)] with z hz
  rw [hz,Pi.sub_apply,map_sub,inner_sub_left]

/-- Linearity in the weak test on the no-slip space. -/
theorem right_sub (hu : u ∈ dir Ω) (x : Velocity Ω) (hv : v ∈ dir Ω) (hw : w ∈ dir Ω) :
    transport u x (v-w)=transport u x v-transport u x w := by
  unfold transport
  rw [← integral_sub (integrable a hu x hv) (integrable a hu x hw)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub v w] with z hz
  rw [hz,Pi.sub_apply,inner_sub_right]

/-- Strong no-slip convergence gives L⁴ convergence with the same
interpolation coefficient. -/
theorem four_limit {U : ℕ → Velocity Ω} (hu : ∀ n, U n ∈ dir Ω) (hv : v ∈ dir Ω)
    (hm : Tendsto U atTop (𝓝 v))
    (hg : Tendsto (fun n => grad Ω (U n)) atTop (𝓝 (grad Ω v))) :
    Tendsto (fun n => normAt (1/2) (U n-v)) atTop (𝓝 0) := by
  have ht := ((tendsto_iff_norm_sub_tendsto_zero.mp hm).const_mul (C^2)).mul
    (tendsto_iff_norm_sub_tendsto_zero.mp hg)
  rw [mul_zero] at ht
  have h : Tendsto (fun n => normAt (1/2) (U n-v)^2) atTop (𝓝 0) :=
    squeeze_zero (fun _ => sq_nonneg _) (fun n => by
      simpa only [map_sub] using fourth a ((dir Ω).sub_mem (hu n) hv)) ht
  have hs := h.sqrt
  rw [Real.sqrt_zero] at hs
  exact hs.congr fun n => Real.sqrt_sq (normAt_nonneg _ _)

end Energy

end CNSAV.Domain
