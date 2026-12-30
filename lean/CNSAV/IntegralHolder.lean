import CNSAV.TensorAction

/-! Hölder bounds for the advective trilinear form, without any
regularity at time zero. The L² factor can be either the gradient
or the advecting velocity. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}

private theorem length_pair {f g : Plane → ℝ} (hf : MemLp f 2 (area Ω)) (hg : MemLp g 2 (area Ω)) :
    (∫ z, f z*g z ∂area Ω) ≤ (eLpNorm f 2 (area Ω)).toReal*(eLpNorm g 2 (area Ω)).toReal := by
  have h := real_inner_le_norm (hf.toLp f) (hg.toLp g)
  rw [L2.inner_def,Lp.norm_toLp,Lp.norm_toLp] at h
  refine le_trans (le_of_eq (integral_congr_ae ?_)) h
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with z hz he
  simp [hz,he,mul_comm]

/-- Integral of any scalar contraction dominated by the product of
two complementary factors and one square-integrable factor. -/
theorem three_factors {E F Y : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedAddCommGroup Y] [NormedSpace ℝ E] [NormedSpace ℝ F]
    {t : ℝ} {x : Mass Ω E} {y : Mass Ω F} {z : Mass Ω Y} {f : Plane → ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (hx : x ∈ finiteAt Ω E t) (hy : y ∈ finiteAt Ω F (1-t))
    (hf : ∀ᵐ a ∂area Ω, ‖f a‖ ≤ ‖x a‖*‖y a‖*‖z a‖) :
    |∫ a, f a ∂area Ω| ≤ normAt t x*normAt (1-t) y*‖z‖ := by
  have h₁ := finiteAt_iff.mp hx
  have h₂ := finiteAt_iff.mp hy
  have h₃ := norm_product_mem ht h₁ h₂
  have h₄ := (Lp.memLp z).norm
  have h₅ := product_bound ht h₁ h₂ (fun x y => ‖x‖*‖y‖) (fun x y => by
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))])
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le (h₃.integrable_mul h₄) hf).trans
  apply (length_pair h₃ h₄).trans
  rw [eLpNorm_norm]
  exact mul_le_mul_of_nonneg_right h₅ (norm_nonneg z)

/-- Integral identity in the mass space. -/
theorem advect_integral (hu : u ∈ bounded Ω) (v w : Velocity Ω) :
    ⟪advect Ω u v,w⟫=∫ z, ⟪multiply (u z) (grad Ω v z),w z⟫ ∂area Ω := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [advect_ae hu v] with z hz
  rw [hz]

/-- Hölder estimate in which the gradient is the mass factor. -/
theorem advect_test (hu : u ∈ bounded Ω) (v : Velocity Ω) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (hw : w ∈ finiteAt Ω Plane (1-t)) :
    |⟪advect Ω u v,w⟫| ≤ normAt t u*‖grad Ω v‖*normAt (1-t) w := by
  rw [advect_integral hu,mul_right_comm]
  apply three_factors ht (finite_of_sup hu t) hw
  filter_upwards with z
  rw [mul_right_comm]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (multiply_bound _ _) (norm_nonneg _))

/-- Hölder estimate in which the advecting velocity is the mass
factor. The endpoint t=1 allows an arbitrary L² test. -/
theorem advect_dual (hu : u ∈ bounded Ω) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hv : grad Ω v ∈ finiteAt Ω Tensor (1-t)) (hw : w ∈ finiteAt Ω Plane t) :
    |⟪advect Ω u v,w⟫| ≤ ‖u‖*normAt (1-t) (grad Ω v)*normAt t w := by
  rw [advect_integral hu,mul_comm,mul_comm ‖u‖,← mul_assoc]
  apply three_factors ht hw hv
  filter_upwards with z
  exact (norm_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_right (multiply_bound _ _) (norm_nonneg _)).trans_eq (by ring))

/-- A bounded gradient makes the weak pairing continuous with
respect to the two undifferentiated mass factors. -/
theorem advect_strong (hu : u ∈ bounded Ω) (hv : grad Ω v ∈ finiteAt Ω Tensor 0)
    (w : Velocity Ω) :
    |⟪advect Ω u v,w⟫| ≤ ‖u‖*normAt 0 (grad Ω v)*‖w‖ := by
  have h := advect_dual hu (v := v) (right_mem_Icc.mpr zero_le_one) (by rwa [sub_self])
    (finite_one w)
  rwa [sub_self,normAt_one] at h

end CNSAV.Domain
