import CNSAV.ShiftModulus
import CNSAV.RadialProfile

/-! Disk integrability of the full-plane translation modulus. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace Upper
variable {r s d M C : ℝ} {p t : Plane} {k : Plane → ℝ} {x y : Whole Plane}

/-- Unnormalized integral of the squared translation modulus in a disk. -/
noncomputable def disk (x : Whole Plane) (d : ℝ) :=
  ∫ p in closedBall (0 : Plane) d, modulus x p

/-- Nonnegativity of the displacement energy. -/
theorem modulus_nonneg (x : Whole Plane) (p : Plane) : 0 ≤ modulus x p :=
  integral_nonneg fun _ => sq_nonneg _

/-- Nonnegativity after disk integration. -/
theorem disk_nonneg (x : Whole Plane) (d : ℝ) : 0 ≤ disk x d :=
  integral_nonneg (modulus_nonneg x)

/-- Every finite disk gives a finite energy, even for plain mass data. -/
theorem disk_finite (x : Whole Plane) (d : ℝ) :
    IntegrableOn (modulus x) (closedBall 0 d) := by
  refine (integrableOn_const (C := (2*‖x‖)^2) measure_closedBall_lt_top.ne).mono'
    (modulus_measurable x).aestronglyMeasurable ?_
  filter_upwards with p
  rw [Real.norm_of_nonneg (modulus_nonneg _ _),modulus,← l2_square (delta_mem x p)]
  exact pow_le_pow_left₀ (norm_nonneg _) (delta_bound x p) _

/-- Profile for the vector displacement on the full plane. -/
noncomputable def translation (x : Whole Plane) : Profile Plane where
  radius := Norm.norm
  energy := modulus x
  radial := measurable_norm
  measurable := (modulus_measurable x).measurable
  radius_nonneg := norm_nonneg
  nonneg := modulus_nonneg x
  zero p h := by simp [norm_eq_zero.mp h,modulus,delta]

end Upper

end CNSAV.Domain
