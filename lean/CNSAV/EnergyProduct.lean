import CNSAV.SymmetricTriangle

/-! Product rule for a primitive in the dual space, with both endpoint terms and no smoothness hypothesis on its integrand. -/

namespace CNSAV.Domain
open Spatial MeasureTheory Filter Set Metric
open scoped RealInnerProductSpace ENNReal Topology

namespace Energy
variable {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {T t s δ : ℝ} {n : ℕ}
variable {d : ℝ → V}
    {B : V →L[ℝ] V}
    {k : ℝ → V}

/-- The quadratic identity on a closed time interval follows by
integrating the two ordered triangles of the derivative pairing.
The initial trace contributes the linear cross term. -/
theorem product (ht : 0 ≤ T) (h : IntegrableOn d (Ioc 0 T))
    (hk : ∀ t ∈ Icc 0 T, k t=k 0+∫ s in Ioc 0 t, d s)
    (hb : ∀ v w, ⟪B v,w⟫=⟪v,B w⟫) :
    IntegrableOn (fun t => ⟪d t,B (k t)⟫) (Ioc 0 T) ∧
    2*(∫ t in Ioc 0 T, ⟪d t,B (k t)⟫)=⟪k T,B (k T)⟫-⟪k 0,B (k 0)⟫ := by
  let μ := volume.restrict (Ioc 0 T)
  have hi : Integrable d μ := h
  obtain ⟨h₀,h₁⟩ := square hi hb
  have he : (fun t => ⟪d t,B (k 0)⟫+⟪d t,B (∫ s in Iic t, d s ∂μ)⟫) =ᵐ[μ]
      fun t => ⟪d t,B (k t)⟫ := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t hm
    rw [hk t (Ioc_subset_Icc_self hm),map_add,inner_add_right]
    simp only [μ,Measure.restrict_restrict measurableSet_Iic,Iic_inter_Ioc_of_le hm.2]
  have ha := hi.inner_const (𝕜 := ℝ) (B (k 0))
  refine ⟨(ha.add h₀).congr he,?_⟩
  rw [← integral_congr_ae he,integral_add ha h₀,mul_add,h₁,hk T (right_mem_Icc.mpr ht)]
  let D := ∫ s, d s ∂μ
  have hc : (∫ t, ⟪d t,B (k 0)⟫ ∂μ)=⟪D,B (k 0)⟫ := by
    rw [real_inner_comm,← integral_inner hi]
    exact integral_congr_ae (Eventually.of_forall fun _ => real_inner_comm _ _)
  rw [hc]
  change 2*⟪D,B (k 0)⟫+⟪D,B D⟫=⟪k 0+D,B (k 0+D)⟫-⟪k 0,B (k 0)⟫
  rw [map_add,inner_add_left,inner_add_right,inner_add_right,
    ← hb (k 0) D,real_inner_comm D (B (k 0))]
  ring

end Energy

end CNSAV.Domain
