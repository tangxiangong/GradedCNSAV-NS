import CNSAV.EnergySpace
import CNSAV.EnergyInterval

/-! Convection on the full no-slip space. Both undifferentiated velocities are in L⁴ and the gradient is in L². -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {T U A C s t r α β : ℝ} {x y u v w z : Velocity Ω}
    {f g : ℝ → Velocity Ω}
namespace Energy
variable (a : Gagliardo Ω (1/2) C)

/-- Continuous weak convection in the order advector, transported
velocity, test. All three arguments below have zero trace. -/
noncomputable def transport (u v w : Velocity Ω) :=
  ∫ z, ⟪action (u z) (grad Ω v z),w z⟫ ∂area Ω

/-- For a bounded advector the weak and strong pairings coincide. -/
theorem transport_strong (hu : u ∈ bounded Ω) (v w : Velocity Ω) :
    transport u v w=⟪advect Ω u v,w⟫ := (advect_integral hu v w).symm

private theorem point (u v w : Velocity Ω) (z : Plane) :
    ‖⟪action (u z) (grad Ω v z),w z⟫‖ ≤ ‖u z‖*‖w z‖*‖grad Ω v z‖ := by
  rw [mul_right_comm]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (multiply_bound _ _) (norm_nonneg _))

include a

/-- Absolute integrability of the pointwise contraction on the polygon. -/
theorem integrable (hu : u ∈ dir Ω) (v : Velocity Ω) (hw : w ∈ dir Ω) :
    Integrable (fun z => ⟪action (u z) (grad Ω v z),w z⟫) (area Ω) := by
  have hm := norm_product_mem (show (1:ℝ)/2 ∈ Icc (0:ℝ) 1 by norm_num)
    (finiteAt_iff.mp (a u hu).1) (g := w) (by
      rw [show (1:ℝ)-1/2=1/2 by norm_num]
      exact finiteAt_iff.mp (a w hw).1)
  refine (hm.integrable_mul (Lp.memLp (grad Ω v)).norm).mono' ?_
    (Eventually.of_forall (point u v w))
  have hc : Continuous (fun p : Plane × Tensor => action p.1 p.2) :=
    (action.continuous.comp continuous_fst).clm_apply continuous_snd
  exact (hc.comp_aestronglyMeasurable
    ((Lp.memLp u).1.prodMk (Lp.memLp (grad Ω v)).1)).inner (Lp.memLp w).1

/-- The precise L⁴–L²–L⁴ bound. -/
theorem holder (hu : u ∈ dir Ω) (v : Velocity Ω) (hw : w ∈ dir Ω) :
    |transport u v w| ≤ normAt (1/2) u*normAt (1/2) w*‖grad Ω v‖ := by
  have ht : (1:ℝ)/2 ∈ Icc (0:ℝ) 1 := by norm_num
  have he : (1:ℝ)-1/2=1/2 := by norm_num
  have h := three_factors ht (a u hu).1 (y := w) (by rw [he]; exact (a w hw).1)
    (z := grad Ω v) (f := fun z => ⟪action (u z) (grad Ω v z),w z⟫)
    (Eventually.of_forall (point u v w))
  rw [he] at h
  exact h

/-- Square of the two-dimensional interpolation estimate in mass
and the homogeneous no-slip norm. -/
theorem fourth (hu : u ∈ dir Ω) :
    normAt (1/2) u^2 ≤ C^2*‖u‖*‖grad Ω u‖ := by
  have h := (a u hu).2
  rw [show (1:ℝ)-1/2=1/2 by norm_num,← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow] at h
  have hs := pow_le_pow_left₀ (normAt_nonneg _ _) h 2
  rwa [mul_pow,mul_pow,Real.sq_sqrt (norm_nonneg _),Real.sq_sqrt (norm_nonneg _)] at hs

end Energy

end CNSAV.Domain
