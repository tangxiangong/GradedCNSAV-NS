import CNSAV.Translation
import CNSAV.FractionalColumns
import CNSAV.Bessel

/-! Quantitative translation continuity of L² fields with one weak derivative. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ} {hs : strong Ω ≤ bounded Ω}
variable {x y z : Whole Plane} {G H : Whole Tensor} {φ : Plane → ℝ} {f : Plane → Plane}
variable {c t : Plane} {s d : ℝ} {B : Radii Ω}

/-- Pointwise multiplication of a tensor by a fixed direction. -/
noncomputable def alongVector (t : Plane) :=
  (action t).compLpL 2 (volume : Measure Plane)

/-- The directional derivative is bounded by the speed times
the Frobenius gradient mass. -/
theorem alongVector_norm (t : Plane) (g : Whole Tensor) :
    ‖alongVector t g‖ ≤ ‖t‖*‖g‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(action t).coeFn_compLp g] with u hu
  change ‖(action t).compLp g u‖ ≤ _
  rw [hu]
  exact multiply_bound _ _

/-- Differentiate translation of a smooth plane field in the L² norm.
Compact support permits an integrable majorant on the unbounded plane. -/
theorem shift_derivative (hx : x ∈ planeSmooth) (t : Plane) (s : ℝ) :
    HasDerivAt (fun r : ℝ => shift Plane (r • t) x)
      (alongVector t (shift Tensor (s • t) (wholeGradient x))) s := by
  obtain ⟨f,hf,hc,he⟩ := hx
  let a := fun (r : ℝ) (z : Plane) => f (z+r • t)
  let p := fun z => fderiv ℝ f (z+s • t) t
  have ha : ∀ᶠ r in 𝓝 s, shift Plane (r • t) x =ᵐ[volume] a r :=
    Eventually.of_forall fun _ => shift_rep _ he
  have hy : alongVector t (shift Tensor (s • t) (wholeGradient x)) =ᵐ[volume] p := by
    refine ((action t).coeFn_compLp' _).trans ?_
    filter_upwards [shift_rep (s • t) (smooth_first hf hc he).2] with z hz
    rw [hz]
    exact jacobian_action _ _ _
  obtain ⟨b,hb,h⟩ := shift_majorant hf hc t s
  exact field_derivative ha hy (Eventually.of_forall (fun _ => line_derivative hf _ _ _)) hb h

/-- Translation difference controlled by the gradient on smooth fields. -/
theorem shift_smooth_bound (hx : x ∈ planeSmooth) (t : Plane) :
    ‖x-shift Plane t x‖ ≤ ‖t‖*‖wholeGradient x‖ := by
  have h (s : ℝ) : ‖alongVector t (shift Tensor (s • t) (wholeGradient x))‖ ≤
      ‖t‖*‖wholeGradient x‖ := by
    have he := alongVector_norm t (shift Tensor (s • t) (wholeGradient x))
    rwa [LinearIsometry.norm_map] at he
  have he := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _ => (shift_derivative hx t r).hasDerivWithinAt) (fun r _ => h r)
    (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)
  simpa [shift_zero] using he

/-- Convergence in the whole-plane H¹ norm implies convergence of
both mass fields and their gradients. -/
theorem first_tendsto {x : Whole Plane} {f : ℕ → Whole Plane}
    (h : Tendsto (fun n => wholeFirst.size (f n-x)) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 x) ∧
    Tendsto (fun n => wholeGradient (f n)) atTop (𝓝 (wholeGradient x)) := by
  constructor
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun _ =>
      le_add_of_nonneg_right (norm_nonneg _)) h
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) _ h
    intro n
    rw [← map_sub]
    exact le_add_of_nonneg_left (norm_nonneg _)

/-- Uniform first-order translation estimate for every H¹ field. -/
theorem shift_bound (a : Core wholeFirst planeSmooth) (hx : x ∈ wholeFirst.space) (t : Plane) :
    ‖x-shift Plane t x‖ ≤ ‖t‖*‖wholeGradient x‖ := by
  obtain ⟨f,hf,he⟩ := a _ hx
  obtain ⟨h₁,h₂⟩ := first_tendsto he
  exact le_of_tendsto_of_tendsto'
    (h₁.sub (((shift Plane t).continuous.tendsto x).comp h₁)).norm
    (h₂.norm.const_mul _) (fun n => shift_smooth_bound (hf n) t)

end CNSAV.Domain
