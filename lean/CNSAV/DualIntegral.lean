import CNSAV.MassHolder

/-! Dual Lebesgue exponents, integrability and representation in the ambient mass space. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : Plane → E} {v : Mass Ω E} {r C : ℝ} {L : Velocity Ω →ₗ[ℝ] Mass Ω E}

/-- The conjugate exponent of 2/r, including both endpoints. -/
theorem index_dual (hr : r ∈ Icc (0:ℝ) 2) :
    ENNReal.HolderTriple (index (2-r)) (index r) 1 := by
  rw [ENNReal.holderTriple_iff,index,index,
    ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top) (Or.inr (by norm_num)),
    ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top) (Or.inr (by norm_num)),
    ← ENNReal.add_div,← ENNReal.ofReal_add (sub_nonneg.mpr hr.2) hr.1,sub_add_cancel]
  norm_num
  exact ENNReal.div_self (by norm_num) (by norm_num)

/-- Pair a possibly non-square-integrable input with a sufficiently
integrable test. Hölder yields both integrability and the real bound. -/
theorem dual_integral (hr : r ∈ Icc (0:ℝ) 2) (hf : MemLp f (index (2-r)) (area Ω))
    (hv : v ∈ finiteAt Ω E r) :
    Integrable (fun a => ⟪f a,v a⟫) (area Ω) ∧
    ‖∫ a, ⟪f a,v a⟫ ∂area Ω‖ ≤ (eLpNorm f (index (2-r)) (area Ω)).toReal*normAt r v := by
  letI := index_dual hr
  have h := finiteAt_iff.mp hv
  have hb : eLpNorm (fun a => ⟪f a,v a⟫) 1 (area Ω) ≤
      eLpNorm f (index (2-r)) (area Ω)*eLpNorm v (index r) (area Ω) := by
    simpa using eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm
      (p := index (2-r)) (q := index r) (r := 1) hf.1 h.1 (inner ℝ) 1
      (Eventually.of_forall fun a => by simpa using norm_inner_le_norm (𝕜 := ℝ) (f a) (v a))
  have ht := ENNReal.mul_lt_top hf.2 h.2
  refine ⟨memLp_one_iff_integrable.mp ⟨hf.1.inner h.1,hb.trans_lt ht⟩,?_⟩
  rw [normAt,← ENNReal.toReal_mul]
  apply (norm_integral_le_lintegral_norm _).trans
  rw [eLpNorm_one_eq_lintegral_enorm] at hb
  exact ENNReal.toReal_mono ht.ne (by simpa only [ofReal_norm_eq_enorm] using hb)

/-- Extend a linear unit-ball estimate by homogeneity, and obtain
finiteness on all tests from finiteness on that same ball. -/
theorem test_rescale (hL : ∀ x, ‖x‖ ≤ 1 → L x ∈ finiteAt Ω E r ∧ normAt r (L x) ≤ C)
    (x : Velocity Ω) : L x ∈ finiteAt Ω E r ∧ normAt r (L x) ≤ C*‖x‖ := by
  by_cases h : x=0
  · subst x
    rw [map_zero,norm_zero,mul_zero]
    have hz := normAt_smul r (0 : Mass Ω E) 0
    rw [zero_smul,norm_zero,zero_mul] at hz
    exact ⟨(finiteAt Ω E r).zero_mem,hz.le⟩
  have hp := norm_pos_iff.mpr h
  let y := ‖x‖⁻¹ • x
  have hy : ‖y‖=1 := by
    rw [show y=‖x‖⁻¹ • x from rfl,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hp.ne']
  have he : L x=‖x‖ • L y := by rw [← map_smul,show y=‖x‖⁻¹ • x from rfl,smul_inv_smul₀ hp.ne']
  obtain ⟨hf,hb⟩ := hL y hy.le
  rw [he,normAt_smul,Real.norm_of_nonneg (norm_nonneg _),mul_comm C]
  exact ⟨(finiteAt Ω E r).smul_mem _ hf,mul_le_mul_of_nonneg_left hb hp.le⟩

end CNSAV.Domain
