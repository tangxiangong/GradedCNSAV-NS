import CNSAV.RTTestBound
import CNSAV.RTIntegralBound

/-! Reference mass and first-derivative estimates for the six smooth edge coefficients. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace Raviart
variable {x y z v w : Plane} {f g : Plane → Plane} {T : Triangle}
    {i j : Fin 3} {s t a b c M : ℝ} {φ ψ : Plane → ℝ}
    {n : ℕ} {h A κ : ℝ} {mesh : Triangulation Ω n h A}
variable {d e : Fin 3 → ℝ × ℝ} {L : Plane →L[ℝ] Plane}
variable {F : Whole Plane} {G : Whole (Plane →L[ℝ] Plane)} {B : Radii simplex}
    {P Q : Plane → Plane →L[ℝ] Plane}

/-- Continuity of the classical divergence on the closed cell. -/
theorem divergence_continuous (hf : ContDiff ℝ ∞ f) : Continuous (divPoint f) := by
  have he (i : Fin 2) : Continuous (fun x => fderiv ℝ f x (axis i) i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      ((hf.continuous_fderiv (by simp)).clm_apply continuous_const)
  exact (he _).add (he _)

/-- For smooth data the fixed boundary observation is estimated on the
interior alone by the divergence formula and integral Cauchy inequality. -/
theorem smooth_observation (j : Fin 3) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Plane → Plane, ContDiff ℝ ∞ f →
      ‖fit (trace f j) s‖^2 ≤ C*((∫ x in interior reference, ‖f x‖^2)+
        ∫ x in interior reference, ‖fderiv ℝ f x‖^2) := by
  obtain ⟨C,hC,h⟩ := probe_bound j s
  refine ⟨(area simplex).real univ*C,mul_nonneg (area_positive _).le hC,?_⟩
  intro f hf
  have hc := divergence_continuous (trial_smooth j s hf)
  have hi := on_reference (hf.continuous.norm.pow 2)
  have hk := on_reference ((hf.continuous_fderiv (by simp)).norm.pow 2)
  have hj : IntegrableOn (fun x => ‖f x‖^2+‖fderiv ℝ f x‖^2) (interior reference) :=
    hi.add hk
  rw [probe_integral hf,mul_assoc,← integral_add hi hk,← integral_const_mul]
  refine (integral_bound simplex hc).trans (mul_le_mul_of_nonneg_left ?_ (area_positive _).le)
  apply integral_mono_ae (on_reference (hc.norm.pow _)) (hj.const_mul _)
  filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with x hx
  exact h _ hf x (interior_subset hx)

end Raviart

end CNSAV.Domain
