import CNSAV.JumpBounds
import CNSAV.LebesgueNorm

/-! Critical Lebesgue powers and truncation at an arbitrary nonnegative height. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace Critical
variable {r p c d a b S D M : ℝ} {μ : Measure Plane}
    {x y : Plane} {E : Type*} [NormedAddCommGroup E] {f : Plane → E} {n : ℕ}

/-- Critical Lebesgue exponent for fractional order `r` in dimension two. -/
noncomputable def power (r : ℝ) := 2/(1-r)

/-- The power is strictly above the mass exponent. -/
theorem two_lt (hr : r ∈ Ioo (0:ℝ) 1) : 2 < power r := by
  rw [power,lt_div_iff₀ (sub_pos.mpr hr.2)]
  linarith [hr.1]

/-- The exponent used in the project agrees with the critical power. -/
theorem index_eq (hr : r ∈ Ioo (0:ℝ) 1) :
    index (1-r) = ENNReal.ofReal (power r) := by
  simp [index,power,ENNReal.ofReal_div_of_pos (sub_pos.mpr hr.2)]

/-- Critical balance for the radius optimization in the ball estimate. -/
theorem balance (hr : r ∈ Ioo (0:ℝ) 1) :
    power r*r+2 = power r := by
  have h := sub_pos.mpr hr.2
  unfold power
  field_simp
  ring

/-- Splitting a power into the critical fraction and the square. -/
theorem split (hr : r ∈ Ioo (0:ℝ) 1) (ha : 0 ≤ a) :
    a^(power r) = (a^(power r))^r*a^2 := by
  have hp : 0 < power r := lt_trans (by norm_num) (two_lt hr)
  have h := hr.1
  rw [← Real.rpow_mul ha,← Real.rpow_two,← Real.rpow_add_of_nonneg ha
    (by positivity) (by norm_num),balance hr]

/-- Norm cut off at height `n`, before taking a Lebesgue power. -/
noncomputable def clip (f : Plane → E) (n : ℕ) (x : Plane) := min ‖f x‖ (n : ℝ)

/-- Truncation is nonnegative. -/
theorem clip_nonneg (f : Plane → E) (n : ℕ) (x : Plane) : 0 ≤ clip f n x :=
  le_min (norm_nonneg _) (by positivity)

/-- The cutoff preserves the one-sided Lipschitz bound of the norm. -/
theorem clip_sub (f : Plane → E) (n : ℕ) (x y : Plane) :
    clip f n x - clip f n y ≤ ‖f x-f y‖ := by
  unfold clip
  rw [sub_le_iff_le_add,add_min]
  exact le_min ((min_le_left _ _).trans (sub_le_iff_le_add.mp (norm_sub_norm_le _ _)))
    ((min_le_right _ _).trans (le_add_of_nonneg_left (norm_nonneg _)))

/-- Every truncated critical power has finite integral for mass data. -/
theorem clip_integrable (hr : r ∈ Ioo (0:ℝ) 1) (hf : MemLp f 2 μ) (n : ℕ) :
    Integrable (fun x => clip f n x ^ power r) μ := by
  have hp := (two_lt hr).le
  refine ((mass_integrable hf).const_mul (((n : ℝ)^power r)^r)).mono'
    ((hf.1.norm.aemeasurable.min aemeasurable_const).pow_const _).aestronglyMeasurable ?_
  filter_upwards with x
  have hx := clip_nonneg f n x
  rw [Real.norm_of_nonneg (by positivity),split hr hx]
  exact mul_le_mul (Real.rpow_le_rpow (by positivity)
    (Real.rpow_le_rpow hx (min_le_right _ _) (by linarith)) hr.1.le)
      (pow_le_pow_left₀ hx (min_le_left _ _) 2) (sq_nonneg _) (by positivity)

end Critical

end CNSAV.Domain
