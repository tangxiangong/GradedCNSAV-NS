import CNSAV.WholeGradient
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Differentiation of mass-valued paths via dominated pointwise slopes. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ} {hs : strong Ω ≤ bounded Ω}
variable {x y z : Whole Plane} {G H : Whole Tensor} {φ : Plane → ℝ} {f : Plane → Plane}
variable {μ : Measure Plane} {s : ℝ} {F : ℝ → Lp Plane 2 μ} {Y : Lp Plane 2 μ}
    {a : ℝ → Plane → Plane} {p : Plane → Plane} {b : Plane → ℝ}

/-- With pointwise representatives on a neighborhood, equality of
the mass difference quotient with the pointwise slope holds a.e.
for each fixed parameter. -/
theorem mass_slope (ha : ∀ᶠ t in 𝓝 s, F t =ᵐ[μ] a t) (hp : Y =ᵐ[μ] p) :
    ∀ᶠ t in 𝓝 s, slope F s t-Y =ᵐ[μ] (fun x => slope (fun r => a r x) s t-p x) := by
  filter_upwards [ha] with t ht
  rw [slope_def_module]
  filter_upwards [Lp.coeFn_sub ((t-s)⁻¹ • (F t-F s)) Y,Lp.coeFn_smul (t-s)⁻¹ (F t-F s),
    Lp.coeFn_sub (F t) (F s),hp,ht,ha.self_of_nhds] with x h₁ h₂ h₃ h₄ h₅ h₆
  simp only [Pi.sub_apply,Pi.smul_apply] at h₁ h₂ h₃
  rw [h₁,h₂,h₃,h₄,h₅,h₆,slope_def_module]

/-- Domination is applied to pointwise slopes, before using a.e.
agreement at each fixed t. This avoids a common exceptional set for
uncountably many parameters. -/
theorem field_derivative (ha : ∀ᶠ t in 𝓝 s, F t =ᵐ[μ] a t) (hp : Y =ᵐ[μ] p)
    (hd : ∀ᵐ x ∂μ, HasDerivAt (fun t => a t x) (p x) s)
    (hb : Integrable (fun x => (b x)^2) μ)
    (hs : ∀ᶠ t in 𝓝[≠] s, ∀ᵐ x ∂μ, ‖slope (fun r => a r x) s t-p x‖ ≤ b x) :
    HasDerivAt F Y s := by
  let D := fun t x => ‖slope (fun r => a r x) s t-p x‖^2
  have h : ∀ᶠ t in 𝓝[≠] s, (fun x => ‖(slope F s t-Y) x‖^2) =ᵐ[μ] D t := by
    filter_upwards [(mass_slope ha hp).filter_mono nhdsWithin_le_nhds] with t ht
    exact ht.mono (fun _ h => congrArg (fun w : Plane => ‖w‖^2) h)
  have hi : Tendsto (fun t => ∫ x, D t x ∂μ) (𝓝[≠] s) (𝓝 (∫ _x, (0:ℝ) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => b x^2) _ _ hb
    · filter_upwards [hd] with x hx
      simpa [D] using (((hasDerivAt_iff_tendsto_slope.mp hx).sub_const (p x)).norm.pow 2)
    · filter_upwards [h] with t ht
      exact ((Lp.aestronglyMeasurable (slope F s t-Y)).norm.pow 2).congr ht
    · filter_upwards [hs] with t ht
      filter_upwards [ht] with x hx
      unfold D
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) hx 2
  rw [integral_zero] at hi
  have hh : Tendsto (fun t => ‖slope F s t-Y‖^2) (𝓝[≠] s) (𝓝 0) := by
    apply hi.congr'
    filter_upwards [h] with t ht
    rw [← integral_congr_ae ht]
    simpa using
      (l2_square (Lp.memLp (slope F s t-Y))).symm
  rw [hasDerivAt_iff_tendsto_slope,tendsto_iff_norm_sub_tendsto_zero]
  simpa [Function.comp_def] using hh.sqrt

end CNSAV.Domain
