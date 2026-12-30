import CNSAV.PlaneMass
import Mathlib.MeasureTheory.Integral.Prod

/-! Weighted integral Cauchy–Schwarz and the product integrability for Young's estimate. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : Plane → ℝ} {u : Plane → E} {F : Plane → Plane → E} {R : ℝ}

/-- A signed integrable kernel costs its L¹ norm. This argument also
covers zero kernels, needed for individual derivative components. -/
theorem weighted_square (hk : Integrable k) (hi : Integrable (fun p => k p • u p))
    (hb : Integrable (fun p => ‖k p‖*‖u p‖^2)) :
    ‖∫ p, k p • u p‖^2 ≤ (∫ p, ‖k p‖)*∫ p, ‖k p‖*‖u p‖^2 := by
  let a := ∫ p, ‖k p‖
  let b := ‖∫ p, k p • u p‖
  have ha : 0 ≤ a := integral_nonneg fun _ => norm_nonneg _
  rcases ha.eq_or_lt with hz|hp
  · have h₀ := (integral_eq_zero_iff_of_nonneg (fun _ => norm_nonneg _) hk.norm).mp hz.symm
    have he : (∫ p, k p • u p)=0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [h₀] with p h
      rw [norm_eq_zero.mp (show ‖k p‖=0 from h),zero_smul,Pi.zero_apply]
    rw [he,norm_zero,zero_pow (by decide),show (∫ p, ‖k p‖)=0 from hz.symm,zero_mul]
  have h := integral_mono ((hi.norm).const_mul (2*a*b))
    ((hb.const_mul (a^2)).add (hk.norm.const_mul (b^2))) (by
      intro p
      simp only [Pi.add_apply,norm_smul]
      linarith only [mul_nonneg (norm_nonneg (k p)) (sq_nonneg (a*‖u p‖-b))])
  simp only [Pi.add_apply] at h
  rw [integral_add (hb.const_mul _) (hk.norm.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul] at h
  have hb₀ : 0 ≤ b := norm_nonneg _
  have h₁ : b ≤ ∫ p, ‖k p • u p‖ := norm_integral_le_integral_norm _
  apply le_of_mul_le_mul_left _ hp
  change a*b^2 ≤ a*(a*(∫ p, ‖k p‖*‖u p‖^2))
  change _ ≤ _+b^2*a at h
  linarith only [h,mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2*a*b)]

/-- Weighted squared density on parameter and physical space. -/
noncomputable def kernelSquare (k : Plane → ℝ) (F : Plane → Plane → E) (p : Plane × Plane) :=
  ‖k p.1‖*‖F p.1 p.2‖^2

omit [NormedSpace ℝ E] in
/-- Product measurability of the weighted square. -/
theorem kernel_square_meas (hk : StronglyMeasurable k)
    (hf : StronglyMeasurable (Function.uncurry F)) :
    StronglyMeasurable (kernelSquare k F) :=
  (hk.norm.comp_measurable measurable_fst).mul (hf.norm.pow 2)

omit [NormedSpace ℝ E] in
/-- A uniform L² estimate is needed only where the kernel is nonzero. -/
theorem kernel_square_le (k : Plane → ℝ) (hm : ∀ p, MemLp (F p) 2 volume)
    (hr : ∀ p, k p ≠ 0 → ‖(hm p).toLp _‖ ≤ R) (p : Plane) :
    (∫ z, kernelSquare k F (p,z)) ≤ ‖k p‖*R^2 := by
  change (∫ z, ‖k p‖*‖F p z‖^2) ≤ _
  rw [integral_const_mul,← l2_square (hm p)]
  by_cases h : k p=0
  · simp [h]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hr p h) 2) (norm_nonneg _)

omit [NormedSpace ℝ E] in
/-- Fubini applies to the signed-kernel square bound without any
compact support restriction on the spatial argument. -/
theorem kernel_square_integrable (hk : Integrable k) (h : StronglyMeasurable k)
    (hf : StronglyMeasurable (Function.uncurry F)) (hm : ∀ p, MemLp (F p) 2 volume)
    (hr : ∀ p, k p ≠ 0 → ‖(hm p).toLp _‖ ≤ R) :
    Integrable (kernelSquare k F) (volume.prod volume) := by
  have hh := kernel_square_meas h hf
  have hn : ∀ z, ‖kernelSquare k F z‖=kernelSquare k F z :=
    fun _ => Real.norm_of_nonneg (by unfold kernelSquare; positivity)
  apply (integrable_prod_iff hh.aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall fun p => (mass_integrable (hm p)).const_mul ‖k p‖,?_⟩
  simp_rw [hn]
  refine Integrable.mono' (hk.norm.mul_const (R^2))
    hh.integral_prod_right'.aestronglyMeasurable ?_
  filter_upwards with p
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => by unfold kernelSquare; positivity))]
  exact kernel_square_le k hm hr p

end CNSAV.Domain
