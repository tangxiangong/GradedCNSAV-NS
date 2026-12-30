import CNSAV.CriticalRestriction
import Mathlib.Analysis.SpecificLimits.Normed

/-! Exponential contraction of the supports compared with the squared harmonic coefficients. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
variable {i j k m n : ℕ} {x y z : Plane} {r s t a b c : ℝ} {φ ψ : Plane → ℝ}
    {T : Triangle} {Ω : Polygon}
variable {u v w : Velocity box}

/-- Positivity of every harmonic coefficient. -/
theorem amplitude_pos (n : ℕ) : 0 < amplitude n :=
  inv_pos.mpr (mul_pos (by positivity) (packet_pos _))

/-- Any positive power of the patch scale beats the reciprocal
square of the prescribed coefficients. -/
theorem patch_decay (hr : 0 < r) :
    Tendsto (fun n => pitch (n+1)^r/(amplitude n)^2) atTop (𝓝 0) := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 2
    (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) hr)
  have he (n : ℕ) : pitch (n+1)^r/(amplitude n)^2=
      ((↑(n+1 : ℕ):ℝ)^2/((2:ℝ)^r)^(n+1))*‖packet 0‖^2 := by
    rw [pitch,amplitude,Real.inv_rpow (by positivity),← Real.rpow_natCast_mul (by norm_num),
      mul_comm (↑(n+1 : ℕ):ℝ) r,Real.rpow_mul_natCast (by norm_num)]
    simp only [Nat.cast_add,Nat.cast_one,div_eq_mul_inv,inv_pow,inv_inv,mul_pow]
    ring
  simp_rw [he]
  simpa using (h.comp (tendsto_add_atTop_nat 1)).mul_const (‖packet 0‖^2)

/-- A fixed positive multiple of the squared coefficients cannot
be bounded by any positive power of the support scale. -/
theorem impossible_patch_bound (hr : 0 < r) (ha : 0 < a)
    (h : ∀ᶠ n in atTop, a*amplitude n^2 ≤ b*pitch (n+1)^r) : False := by
  have hl : Tendsto (fun n => b*(pitch (n+1)^r/amplitude n^2)) atTop (𝓝 0) := by
    simpa using (patch_decay hr).const_mul b
  apply ha.not_ge
  apply ge_of_tendsto hl
  filter_upwards [h] with n hn
  rwa [← mul_div_assoc,le_div_iff₀ (sq_pos_of_pos (amplitude_pos n))]

end CNSAV.Experiment
