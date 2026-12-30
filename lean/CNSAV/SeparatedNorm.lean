import CNSAV.KernelJump
import CNSAV.HomogeneousScaling

/-! The ordinary fractional Sobolev norm on the plane controlled by mass and the highest-order seminorm. -/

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
variable {M : ℝ}

/-- The norm of the smoothing error needs only the fractional
seminorm, with no contribution from the undifferentiated norm. -/
theorem fractional_error [CompleteSpace E] (hr : 0 < r)
    (hM : ∀ p, ‖density p‖ ≤ M) (hX : X ∈ (fractionalClass E volume r).space) :
    ‖X-unit_density.mass X‖ ≤ Real.sqrt M*‖(jump_graph E volume r).map X‖ := by
  have hm := (norm_nonneg _).trans (hM 0)
  have hi : Integrable (differences r X) (volume.prod volume) := by
    apply (mass_integrable (fractional_mem.mp hX)).congr
    exact Eventually.of_forall (jump_sq r X)
  let Y := X-unit_density.mass X
  have h : ∀ᵐ z ∂volume, ‖Y z‖^2 ≤ M*∫ y, differences r X (z,y) := by
    filter_upwards [Lp.coeFn_sub X (unit_density.mass X),unit_density.mass_ae X,
      hi.prod_right_ae] with z he ha hz
    unfold Y
    rw [he,Pi.sub_apply,ha]
    exact point_error hr hM X z hz
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  have he : ‖Y‖^2=∫ z, ‖Y z‖^2 := by simpa using l2_square (Lp.memLp Y)
  rw [mul_pow,Real.sq_sqrt hm,jump_integral hX,integral_prod _ hi,← integral_const_mul]
  exact he.le.trans (integral_mono_ae (mass_integrable (Lp.memLp Y))
    (hi.integral_prod_left.const_mul _) h)

/-- The separation coefficient involves only the fixed unit bump. -/
noncomputable def separationCost :=
  1+derivativeWeight density+Real.sqrt density_bound.choose

/-- The separation coefficient dominates one. -/
theorem separation_one : 1 ≤ separationCost := by
  unfold separationCost
  linarith only [derivativeWeight_nonneg density,Real.sqrt_nonneg density_bound.choose]

/-- Separate the two orders before applying the dilation. The low
frequencies of the gradient are estimated by differentiating the
kernel and the remaining part by the two-point integral. -/
theorem high_separate (hr : 0 < r) (hx : x ∈ (wholeHigh r).space) :
    (wholeHigh r).size x ≤ separationCost*(‖x‖+homogeneous r x) := by
  have hg : wholeGradient x ∈ (fractionalClass Tensor volume r).space := hx.2
  have he := fractional_error hr density_bound.choose_spec.2 hg
  have h := (unit_density.gradient x).2
  rw [unit_density.commute hx.1] at h
  have hn := norm_sub_le_norm_sub_add_norm_sub (wholeGradient x)
    (unit_density.mass (wholeGradient x)) 0
  rw [sub_zero,sub_zero] at hn
  change ‖x‖+(‖wholeGradient x‖+‖(jump_graph Tensor volume r).map (wholeGradient x)‖) ≤ _
  unfold separationCost homogeneous
  linarith only [h,he,hn,mul_nonneg (derivativeWeight_nonneg density)
    (norm_nonneg ((jump_graph Tensor volume r).map (wholeGradient x))),
    mul_nonneg (Real.sqrt_nonneg density_bound.choose) (norm_nonneg x)]

end CNSAV.Domain
