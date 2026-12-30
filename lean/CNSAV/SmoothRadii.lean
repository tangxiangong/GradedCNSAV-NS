import CNSAV.SmoothMaximum
import CNSAV.FourthPower

/-! At radius s², the smoothed mass costs s⁻² and the smoothed gradient costs only s⁻¹. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ} {hs : strong Ω ≤ bounded Ω}
variable {x y z : Whole Plane} {G H : Whole Tensor} {φ : Plane → ℝ} {f : Plane → Plane}
variable {c t : Plane} {s d : ℝ} {B : Radii Ω}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {k l : Plane → ℝ} {X Y : Whole E}
variable {M H₀ D : ℝ}

/-- A positive fourth root majorant for the fixed unit density. -/
theorem density_fourth : ∃ M : ℝ, 1 ≤ M ∧ ∀ p, ‖density p‖ ≤ M^4 := by
  obtain ⟨m,hm,h⟩ := density_bound
  have hh : 1 ≤ 1+m := le_add_of_nonneg_right hm
  exact ⟨_,hh,fun p => (h p).trans ((le_add_of_nonneg_left zero_le_one).trans
    (le_self_pow₀ hh (by decide)))⟩

variable (hM : ∀ p, ‖density p‖ ≤ M^4) (hp : 0 < s)
include hM hp

/-- At this parametrization of the radius the density scales
with the fourth power of the inverse parameter. -/
theorem scaled_fourth (p : Plane) : ‖scaledDensity (s^2) p‖ ≤ (M/s)^4 := by
  change ‖(s^2)⁻¹^2*density (zoom 0 (s^2)⁻¹ p)‖ ≤ _
  rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (hM _) (sq_nonneg _)).trans_eq (by field_simp)

/-- The coarse-scale pointwise bound depends only on the mass. -/
theorem smoothed_value (x : Whole Plane) (t : Plane) :
    ‖convolve (scaledDensity (s^2)) x t‖ ≤ (M/s)^2*‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,← pow_mul,show (2:ℕ)*2=4 by decide]
  exact (scaled_density (sq_pos_of_pos hp)).pointwise_two (scaled_fourth hM hp) x t

/-- The first weak derivatives commute with convolution after
zero extension. The fourth-power estimate yields the stated
Lipschitz constant without differentiating a zero-extended gradient. -/
theorem smoothed_slope (hm : 1 ≤ M) (hu : u ∈ dir Ω)
    (hg : grad Ω u ∈ finiteAt Ω Tensor (1/2)) (t : Plane) :
    ‖fderiv ℝ (convolve (scaledDensity (s^2)) (spread Ω Plane u)) t‖ ≤
      (M/s)*normAt (1/2) (grad Ω u) := by
  have a := scaled_density (sq_pos_of_pos hp)
  refine (jacobian_op _ t).trans ?_
  rw [a.toKernel.move_derivative (spread_first hu).1,wholeGradient,
    whole_graph.eval (spread_gradient hu)]
  have hb := zero_lt_one.trans_le hm
  have h₀ := normAt_nonneg (1/2) (grad Ω u)
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
  obtain ⟨hi,he⟩ := spread_four hg
  rw [mul_pow,← he]
  exact a.pointwise_four (scaled_fourth hM hp) _ hi t

end CNSAV.Domain
