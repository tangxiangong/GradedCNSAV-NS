import CNSAV.WeightedSquare

/-! Young's L¹ × L² estimate, also for averages of translation differences. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : Plane → ℝ} {u : Plane → E} {F : Plane → Plane → E} {R : ℝ}

omit [NormedSpace ℝ E] in
/-- The integral in the spatial variable of the parameter average
of the squares is bounded by the uniform squared mass times the
kernel L¹ norm. -/
theorem integrated_square (hk : Integrable k) (h : StronglyMeasurable k)
    (hf : StronglyMeasurable (Function.uncurry F)) (hm : ∀ p, MemLp (F p) 2 volume)
    (hr : ∀ p, k p ≠ 0 → ‖(hm p).toLp _‖ ≤ R) :
    (∫ z, ∫ p, ‖k p‖*‖F p z‖^2) ≤ (∫ p, ‖k p‖)*R^2 := by
  have hi := kernel_square_integrable hk h hf hm hr
  rw [← integral_integral_swap (f := fun p z => ‖k p‖*‖F p z‖^2) hi,← integral_mul_const]
  exact integral_mono hi.integral_prod_left (hk.norm.mul_const _) (kernel_square_le k hm hr)

/-- The averaged mass vector is square integrable, with no finite
domain assumption. The estimate depends only on the kernel L¹ norm
and a common bound on the mass of the fields being averaged. -/
theorem kernel_young (hk : Integrable k) (h : StronglyMeasurable k)
    (hf : StronglyMeasurable (Function.uncurry F)) (hm : ∀ p, MemLp (F p) 2 volume)
    (hr : ∀ p, k p ≠ 0 → ‖(hm p).toLp _‖ ≤ R)
    (hi : ∀ z, Integrable (fun p => k p • F p z)) (hR : 0 ≤ R) :
    ∃ a : MemLp (fun z => ∫ p, k p • F p z) 2 volume, ‖a.toLp _‖ ≤ (∫ p, ‖k p‖)*R := by
  let b := ∫ p, ‖k p‖
  have hb : 0 ≤ b := integral_nonneg fun _ => norm_nonneg _
  let g := fun z => ∫ p, k p • F p z
  have hg : StronglyMeasurable g :=
    ((h.comp_measurable measurable_fst).smul hf).integral_prod_left'
  have hu := kernel_square_integrable hk h hf hm hr
  have hu' : Integrable (fun z => b*∫ p, ‖k p‖*‖F p z‖^2) :=
    hu.integral_prod_right.const_mul b
  have ht : ∀ᵐ z ∂volume, ‖g z‖^2 ≤ b*∫ p, ‖k p‖*‖F p z‖^2 := by
    filter_upwards [hu.prod_left_ae] with z hz
    exact weighted_square (u := fun p => F p z) hk (hi z) hz
  have hm' : Integrable (fun z => ‖g z‖^2) := by
    refine Integrable.mono' hu' (hg.norm.pow _).aestronglyMeasurable ?_
    filter_upwards [ht] with z hz
    rwa [Real.norm_of_nonneg (sq_nonneg _)]
  have hi' := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mpr hm'
  refine ⟨hi',(sq_le_sq₀ (norm_nonneg _) (mul_nonneg hb hR)).mp ?_⟩
  rw [l2_square,mul_pow]
  apply (integral_mono_ae hm' hu' ht).trans
  rw [integral_const_mul,pow_two,mul_assoc]
  exact mul_le_mul_of_nonneg_left (integrated_square hk h hf hm hr) hb

end CNSAV.Domain
