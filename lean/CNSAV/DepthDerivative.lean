import CNSAV.Depth
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! One-sided differentiation of a smooth parametric integral on the fixed compact polygon. -/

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

/-- A differentiable scalar whose value at one dominates the left
neighborhood has a nonnegative derivative there. -/
theorem left_maximum {f : ℝ → ℝ} (hd : HasDerivAt f a 1)
    (hm : ∀ t ∈ Ioc (0:ℝ) 1, f t ≤ f 1) : 0 ≤ a := by
  have ht := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
    (show 𝓝[<] (1:ℝ) ≤ 𝓝[≠] (1:ℝ) from nhdsWithin_mono _ (fun _ h => ne_of_lt h))
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t hi hp
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hm _ ⟨hp,le_of_lt hi⟩)) (sub_nonpos.mpr (le_of_lt hi))

/-- Continuous derivatives on a compact time interval and the closed
polygon provide an integrable local bound for parameter differentiation. -/
theorem variation_derivative (Ω : Polygon) {F H : ℝ → Plane → ℝ}
    (hf : ∀ t, Continuous (F t)) (hc : Continuous (Function.uncurry H))
    (hd : ∀ t x, HasDerivAt (fun s => F s x) (H t x) t) :
    HasDerivAt (fun t => ∫ x, F t x ∂area Ω) (∫ x, H 1 x ∂area Ω) 1 := by
  obtain ⟨M,hm⟩ := ((isCompact_closedBall (1:ℝ) 1).prod (compact_closure Ω)).exists_bound_of_continuousOn
    hc.continuousOn
  have he : Continuous (H 1) := hc.comp (continuous_const.prodMk continuous_id)
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := H)
    (bound := fun _ => M) (by norm_num : (0:ℝ) < 1)
    (Eventually.of_forall fun t => (hf t).aestronglyMeasurable) (area_integrable Ω (hf 1))
    he.aestronglyMeasurable _ (integrable_const _) (Eventually.of_forall fun x t _ => hd t x)).2
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  exact fun t ht => hm (t,x) ⟨ball_subset_closedBall ht,subset_closure hx⟩

/-- Smooth scalar data have a continuous Cartesian gradient. -/
theorem nabla_smooth (hf : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (nabla φ) :=
  (contDiff_piLp _).mpr fun _ => (hf.fderiv_right (by simp)).clm_apply contDiff_const

/-- Weighted energy density in the radial estimate. -/
noncomputable def energy (B : Radii Ω) (φ : Plane → ℝ) (x : Plane) :=
  depth B x^2*‖nabla φ x‖^2

/-- Nonnegativity of the weighted density. -/
theorem energy_nonneg (B : Radii Ω) (φ : Plane → ℝ) (x : Plane) : 0 ≤ energy B φ x :=
  mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Continuity of the weighted density for each smooth input. -/
theorem energy_cont (B : Radii Ω) (hf : ContDiff ℝ ∞ φ) : Continuous (energy B φ) :=
  ((depth_cont B).pow 2).mul ((nabla_smooth hf).continuous.norm.pow 2)

end Conjugacy

end CNSAV.Domain
