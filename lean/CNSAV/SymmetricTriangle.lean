import CNSAV.EnergyInterval
import Mathlib.MeasureTheory.Integral.Prod

/-! The two ordered halves of an integrable symmetric kernel have the same integral for an atomless time measure. -/

namespace CNSAV.Domain
open Spatial MeasureTheory Filter Set Metric
open scoped RealInnerProductSpace ENNReal Topology

namespace Energy
variable {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {T t s δ : ℝ} {n : ℕ}
variable {μ : Measure ℝ} [SFinite μ] [NoAtoms μ] {d : ℝ → V}
    {B : V →L[ℝ] V}

/-- Integrate a symmetric scalar kernel on the lower triangle. The
diagonal is negligible and exchange of integration is justified by
absolute integrability on the full square. -/
theorem triangle {ψ : ℝ → ℝ → ℝ} (h : Integrable (Function.uncurry ψ) (μ.prod μ))
    (he : ∀ x y, ψ x y=ψ y x) (hi : ∀ x, Integrable (ψ x) μ) :
    Integrable (fun x => ∫ y in Iic x, ψ x y ∂μ) μ ∧
    2*(∫ x, ∫ y in Iic x, ψ x y ∂μ ∂μ)=∫ x, ∫ y, ψ x y ∂μ ∂μ := by
  let F (x y : ℝ) := if y ≤ x then ψ x y else 0
  have hf : Integrable (Function.uncurry F) (μ.prod μ) := by
    exact h.indicator (measurableSet_le measurable_snd measurable_fst)
  have hl (x) : (∫ y, F x y ∂μ)=∫ y in Iic x, ψ x y ∂μ :=
    integral_indicator measurableSet_Iic
  have hr (x) : (∫ y, F y x ∂μ)=∫ y in Ioi x, ψ x y ∂μ := by
    rw [← integral_Ici_eq_integral_Ioi,← integral_indicator measurableSet_Ici]
    apply integral_congr_ae
    filter_upwards with y
    simp only [F,indicator,mem_Ici,he y x]
  have h₁ : Integrable (fun x => ∫ y, F x y ∂μ) μ := hf.integral_prod_left
  have h₂ : Integrable (fun x => ∫ y, F y x ∂μ) μ := hf.integral_prod_right
  have h₃ := integral_integral_swap (f := F) hf
  simp_rw [hl,hr] at h₃
  simp_rw [hl] at h₁
  simp_rw [hr] at h₂
  refine ⟨h₁,?_⟩
  rw [two_mul]
  conv_lhs => rhs; rw [h₃]
  rw [← integral_add h₁ h₂]
  apply integral_congr_ae
  filter_upwards with x
  exact intervalIntegral.integral_Iic_add_Ioi (hi x).integrableOn (hi x).integrableOn

/-- Product formula for an indefinite Bochner integral with values
in a real Hilbert space. No pointwise differentiability is needed. -/
theorem square (h : Integrable d μ) (hb : ∀ v w, ⟪B v,w⟫=⟪v,B w⟫) :
    Integrable (fun t => ⟪d t,B (∫ s in Iic t, d s ∂μ)⟫) μ ∧
    2*(∫ t, ⟪d t,B (∫ s in Iic t, d s ∂μ)⟫ ∂μ)=
      ⟪∫ t, d t ∂μ,B (∫ t, d t ∂μ)⟫ := by
  let ψ (x y : ℝ) := ⟪d x,B (d y)⟫
  have hB := B.integrable_comp h
  have hi : Integrable (Function.uncurry ψ) (μ.prod μ) := by
    refine (h.norm.mul_prod hB.norm).mono' ?_ ?_
    · exact h.1.comp_fst.inner hB.1.comp_snd
    · filter_upwards with p using norm_inner_le_norm _ _
  have he (x y) : ψ x y=ψ y x := by
    unfold ψ
    rw [← hb,real_inner_comm]
  have hs := triangle hi he (fun x => hB.const_inner (d x))
  have hk (x : ℝ) : (∫ y in Iic x, ψ x y ∂μ)=⟪d x,B (∫ y in Iic x, d y ∂μ)⟫ :=
    (integral_inner hB.integrableOn _).trans
      (congrArg (fun v => ⟪d x,v⟫) (B.integral_comp_comm h.integrableOn))
  simp_rw [hk] at hs
  refine ⟨hs.1,hs.2.trans ?_⟩
  rw [real_inner_comm,← integral_inner h]
  apply integral_congr_ae
  filter_upwards with t
  unfold ψ
  rw [integral_inner hB,B.integral_comp_comm h,real_inner_comm]

end Energy

end CNSAV.Domain
