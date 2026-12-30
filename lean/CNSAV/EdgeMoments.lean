import CNSAV.EdgeProjection

/-! Moment preservation, orientation changes and linearity of the normal projection. -/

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

/-- Every affine test on the interval has exactly the original
moment. Fubini applies on the entire compact parameter square. -/
theorem moments (hb : Continuous b₀) (a b : ℝ) :
    (∫ s in (0:ℝ)..1, fit b₀ s*(a+b*s))=∫ s in (0:ℝ)..1, b₀ s*(a+b*s) := by
  let F (s t : ℝ) := kernel s t*b₀ t*(a+b*s)
  have hc : Continuous (Function.uncurry F) := by
    unfold Function.uncurry F kernel
    fun_prop
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc (0:ℝ) 1)).prod (volume.restrict (Ioc (0:ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
      |>.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have he (t s : ℝ) : F s t=b₀ t*(kernel t s*(a+b*s)) := by unfold F kernel; ring
  have hs (s) : (∫ t in Ioc (0:ℝ) 1, F s t)=fit b₀ s*(a+b*s) := by
    unfold F fit
    rw [integral_mul_const,intervalIntegral.integral_of_le zero_le_one]
  have ht (t) : (∫ s in Ioc (0:ℝ) 1, F s t)=b₀ t*(a+b*t) := by
    simp_rw [he]
    rw [integral_const_mul,← intervalIntegral.integral_of_le zero_le_one]
    exact congrArg (b₀ t * ·) (fit_affine a b t)
  rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one]
  simpa only [hs,ht] using integral_integral_swap (f := F) hi

/-- Multiplying a flux by its constant area factor commutes with projection. -/
theorem fit_scale (c : ℝ) (b : ℝ → ℝ) (s : ℝ) : fit (fun t => c*b t) s=c*fit b s := by
  unfold fit
  simp_rw [mul_left_comm (kernel s _) c]
  exact intervalIntegral.integral_const_mul _ _

/-- Continuous trace differences are projected by subtracting
their projected normal traces. -/
theorem fit_sub (h₀ : Continuous b₀) (h₁ : Continuous b₁) (s : ℝ) :
    fit (fun t => b₀ t-b₁ t) s=fit b₀ s-fit b₁ s := by
  unfold fit
  simp_rw [mul_sub]
  exact intervalIntegral.integral_sub
    (((kernel_continuous _).mul h₀).intervalIntegrable _ _)
    (((kernel_continuous _).mul h₁).intervalIntegrable _ _)

/-- Zero flux on the closed parameter interval forces both fitted coefficients to vanish. -/
theorem fit_zero (hz : ∀ t ∈ Icc (0:ℝ) 1, b₀ t=0) (s : ℝ) : fit b₀ s=0 := by
  unfold fit
  rw [intervalIntegral.integral_of_le zero_le_one]
  apply setIntegral_eq_zero_of_forall_eq_zero
  exact fun t ht => mul_eq_zero_of_right _ (hz _ (Ioc_subset_Icc_self ht))

end Raviart

end CNSAV.Domain
