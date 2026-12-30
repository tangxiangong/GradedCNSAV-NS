import CNSAV.NormalCoordinates
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The orthogonal affine projection of a scalar trace in the oriented unit parameter. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace Raviart
variable {x y z v w : Plane} {f g : Plane → Plane} {T : Triangle}
    {i j : Fin 3} {s t a b c M : ℝ} {φ ψ : Plane → ℝ}
    {n : ℕ} {h A κ : ℝ} {mesh : Triangulation Ω n h A}
variable {b₀ b₁ : ℝ → ℝ}

/-- Integral kernel of the degree-one projection on the unit interval. -/
noncomputable def kernel (s t : ℝ) := 4-6*s-6*t+12*s*t

/-- The projected normal trace at a prescribed parameter value. -/
noncomputable def fit (b : ℝ → ℝ) (s : ℝ) :=
  ∫ t in (0:ℝ)..1, kernel s t*b t

/-- Kernel continuity is independent of the end at which a side starts. -/
theorem kernel_continuous (s : ℝ) : Continuous (kernel s) := by unfold kernel; fun_prop

/-- Reversing the interval orientation preserves the physical trace. -/
theorem reverse (b : ℝ → ℝ) (s : ℝ) :
    fit (fun t => b (1-t)) s=fit b (1-s) := by
  have he (t) : kernel s t=kernel (1-s) (1-t) := by unfold kernel; ring
  unfold fit
  simp_rw [he]
  simpa using intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := 1)
    (fun t => kernel (1-s) t*b t) 1

/-- Compute the affine projection from the constant and first moments. -/
theorem formula (hb : Continuous b₀) (s : ℝ) :
    fit b₀ s=(4-6*s)*(∫ t in (0:ℝ)..1, b₀ t)+
      (12*s-6)*∫ t in (0:ℝ)..1, t*b₀ t := by
  have e (t) : kernel s t*b₀ t=(4-6*s)*b₀ t+(12*s-6)*(t*b₀ t) := by
    unfold kernel
    ring
  unfold fit
  simp_rw [e]
  rw [intervalIntegral.integral_add ((hb.intervalIntegrable _ _).const_mul _)
    (((continuous_id'.mul hb).intervalIntegrable _ _).const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]

/-- The output is the affine interpolation of its own two endpoint values. -/
theorem fit_line (hb : Continuous b₀) (s : ℝ) :
    fit b₀ s=(1-s)*fit b₀ 0+s*fit b₀ 1 := by
  rw [formula hb,formula hb,formula hb]
  ring

/-- Projected traces are continuous in the side parameter. -/
theorem fit_continuous (hb : Continuous b₀) : Continuous (fit b₀) := by
  rw [funext (formula hb)]
  fun_prop

/-- Affine functions on the oriented edge are reproduced exactly. -/
theorem fit_affine (a b s : ℝ) : fit (fun t => a+b*t) s=a+b*s := by
  have h : Continuous (fun t : ℝ => a+b*t) := by fun_prop
  rw [formula h]
  have e (t : ℝ) : t*(a+b*t)=a*t+b*t^2 := by ring
  simp_rw [e]
  have h₁ := continuous_id'.intervalIntegrable (μ := volume) (0:ℝ) 1
  have h₂ := (continuous_id'.pow 2).intervalIntegrable (μ := volume) (0:ℝ) 1
  rw [intervalIntegral.integral_add (intervalIntegrable_const) (h₁.const_mul _),
    intervalIntegral.integral_add (h₁.const_mul _) (h₂.const_mul _),
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_id,integral_pow]
  norm_num
  ring

end Raviart

end CNSAV.Domain
