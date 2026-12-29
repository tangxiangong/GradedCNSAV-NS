import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CNSAV

/-- Convert a startup budget proportional to the first step into the
prefix budget on a power-graded grid. Here `t` is the first positive node
and `u` is the node at which the prefix is evaluated. -/
theorem local_error_startup_budget {t u τ α B C startup : ℝ}
    (ht : 0 < t) (htu : t ≤ u) (hα : (3:ℝ)/4 ≤ α) (hC : 0 ≤ C)
    (scale : t^(1-α) ≤ B*τ) (first : startup ≤ C*t) :
    startup ≤ (C*B^4)*τ^4*u^(4*α-3) := by
  have pow_bound := pow_le_pow_left₀ (Real.rpow_nonneg ht.le _) scale 4
  have ht_pow : t = (t^(1-α))^4*t^(4*α-3) := by
    rw [← Real.rpow_mul_natCast ht.le,← Real.rpow_add ht,
      show (1-α)*(4:ℕ)+(4*α-3) = 1 by norm_num; ring,Real.rpow_one]
  have hpow := Real.rpow_le_rpow ht.le htu (show 0 ≤ 4*α-3 by linarith only [hα])
  calc
    _ ≤ C*t := first
    _ = C*((t^(1-α))^4*t^(4*α-3)) := congrArg (C*·) ht_pow
    _ ≤ C*((B*τ)^4*t^(4*α-3)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right pow_bound (Real.rpow_nonneg ht.le _)) hC
    _ ≤ C*((B*τ)^4*u^(4*α-3)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hpow (by positivity)) hC
    _ = _ := by ring

/-- Extract the nodal mass bound from its positive-time weighted budget.
This also applies at the first backward Euler node. -/
theorem local_error_nodal_bound {u τ α D err : ℝ} (hu : 0 < u) (hD : 0 ≤ D)
    (weighted : u*err^2 ≤ D*τ^4*u^(4*α-3)) :
    |err| ≤ Real.sqrt D*τ^2*u^(2*α-2) := by
  let p := 2*α-2
  have ep : u^(4*α-3) = u*(u^p)^2 := by
    rw [show 4*α-3 = 1+p*(2:ℝ) by dsimp [p]; ring,
      Real.rpow_add hu,Real.rpow_one,Real.rpow_mul hu.le,Real.rpow_two]
  have sq : err^2 ≤ D*τ^4*(u^p)^2 := by
    rw [ep] at weighted
    apply le_of_mul_le_mul_left _ hu
    convert weighted using 1
    ring
  change |err| ≤ Real.sqrt D*τ^2*u^p
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt hD]
  convert sq using 1
  ring

end CNSAV
