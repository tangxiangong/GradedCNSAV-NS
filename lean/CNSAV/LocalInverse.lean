import CNSAV.AreaLower
import CNSAV.ReferenceInverse

/-! Transfer both polynomial inverse inequalities to any shape-regular cell. -/

namespace CNSAV.FEM
open Set MeasureTheory Filter Metric
open scoped ContDiff ENNReal Topology RealInnerProductSpace

variable {Ω : Polygon} {n k : ℕ} {h A : ℝ} {mesh : Triangulation Ω n h A}
    {T : Triangle} {ι : Type*} [Fintype ι]
    {p q : Plane → EuclideanSpace ℝ ι}
variable {κ C : ℝ}

/-- The pullback derivative controls a physical derivative, including
the one factor of the inverse frame required for differentiation. -/
theorem Triangle.Shape.derivative_lower (s : T.Shape h κ) (hp : PolyField k p) (x : Plane) :
    h^2*‖fderiv ℝ p (T.map x)‖^2 ≤
      κ^2*‖fderiv ℝ (p ∘ T.map) x‖^2 := by
  have ht := s.pos
  have he : fderiv ℝ p (T.map x)=
      (fderiv ℝ (p ∘ T.map) x).comp T.frame.symm.toContinuousLinearMap := by
    rw [((hp.smooth.differentiable (by simp) (T.map x)).hasFDerivAt.comp x
      (T.derivative x)).fderiv]
    ext v
    simp
  have hh := (ContinuousLinearMap.opNorm_comp_le
    (fderiv ℝ (p ∘ T.map) x) T.frame.symm.toContinuousLinearMap).trans
    (mul_le_mul_of_nonneg_left s.inverse_frame (norm_nonneg _))
  rw [← he,← mul_div_assoc,le_div_iff₀ ht] at hh
  rw [← mul_pow,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith only [hh]) _

/-- First-derivative inverse estimate in physical coordinates. The
Jacobian cancels because both norms use the same exponent. -/
theorem ReferenceBound.physical_gradient (ref : ReferenceBound ι k C)
    (s : T.Shape h κ) (hp : PolyField k p) :
    h^2*(∫ x in interior T.cell, ‖fderiv ℝ p x‖^2) ≤
      (κ*C)^2*(∫ x in interior T.cell, ‖p x‖^2) := by
  have hi := mass_integrable (compact_mass compact_reference
    ((hp.smooth.continuous_fderiv (by simp)).comp T.change.continuous))
  have hj := mass_integrable (compact_mass compact_reference
    ((hp.pull T).smooth.continuous_fderiv (by simp)))
  have hh := integral_mono (hi.const_mul (h^2)) (hj.const_mul (κ^2))
    (s.derivative_lower hp)
  rw [integral_const_mul,integral_const_mul] at hh
  have h₁ := hh.trans (mul_le_mul_of_nonneg_left (ref.gradient _ (hp.pull T)) (sq_nonneg _))
  rw [T.cell_integral,T.cell_integral,smul_eq_mul,smul_eq_mul,mul_left_comm,
    mul_left_comm ((κ*C)^2),mul_pow,mul_assoc (κ^2)]
  exact mul_le_mul_of_nonneg_left h₁ T.jac_pos.le

/-- Mass-to-supremum bound, with the area lower bound supplying
the single physical inverse power in dimension two. -/
theorem ReferenceBound.physical_value (ref : ReferenceBound ι k C)
    (s : T.Shape h κ) (hp : PolyField k p) {x : Plane} (hx : x ∈ interior T.cell) :
    h^2*‖p x‖^2 ≤ (2*κ*C)^2*(∫ x in interior T.cell, ‖p x‖^2) := by
  rw [← T.image_interior] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  have h₁ := mul_le_mul_of_nonneg_left (ref.value _ (hp.pull T) _ hy)
    (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg κ)) T.jac_pos.le)
  have h₂ := mul_le_mul_of_nonneg_right s.area_lower (sq_nonneg ‖p (T.map y)‖)
  rw [T.cell_integral,smul_eq_mul]
  apply (h₂.trans h₁).trans
  simp only [Function.comp_apply]
  have hn : 0 ≤ ∫ x in interior reference, ‖p (T.map x)‖^2 :=
    integral_nonneg fun _ => sq_nonneg _
  have hj := T.jac_pos
  linarith only [show 0 ≤ κ^2*C^2*T.jac*(∫ x in interior reference, ‖p (T.map x)‖^2)
    from by positivity]

end CNSAV.FEM
