import CNSAV.MassHelmholtz

/-! Passage from a weak gradient with a Poincaré estimate to a Hilbert test space. The gradient need not be continuous in the mass norm. -/

namespace CNSAV.Domain
open Spatial MeasureTheory Filter Set Metric
open scoped RealInnerProductSpace ENNReal Topology

namespace Stationary
variable {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T t s δ : ℝ} {n : ℕ}
variable {X : Submodule ℝ H} {G : H →ₗ[ℝ] V} {C : ℝ}

/-- The physical image used to equip the admissible fields X with the
norm of the gradient G. -/
def gradients (X : Submodule ℝ H) (G : H →ₗ[ℝ] V) := LinearMap.range (G.comp X.subtype)

omit [CompleteSpace H] [CompleteSpace V] in
/-- Poincaré gives an inverse in the mass topology for each admissible
gradient. No global inverse of the differential operator is used. -/
theorem inverse (h : ∀ v ∈ X, ‖v‖ ≤ C*‖G v‖) :
    ∃ J : gradients X G →L[ℝ] H, (∀ v, J v ∈ X ∧ G (J v)=v) ∧
      ∀ x ∈ X, ∃ v, J v=x := by
  have hi : Function.Injective (G.comp X.subtype) := by
    intro u v e
    have he := h _ (X.sub_mem u.prop v.prop)
    rw [map_sub,show G u=G v from e,sub_self,norm_zero,mul_zero] at he
    exact Subtype.ext (sub_eq_zero.mp (norm_le_zero_iff.mp he))
  let I : X ≃ₗ[ℝ] gradients X G := LinearEquiv.ofInjective (G.comp X.subtype) hi
  have he (z : gradients X G) : G (I.symm z : X)=z :=
    congrArg Subtype.val (I.apply_symm_apply z)
  have hb (z : gradients X G) : ‖X.subtype.comp I.symm.toLinearMap z‖ ≤ C*‖z‖ := by
    have hp := h _ (I.symm z).prop
    rw [he] at hp
    exact hp
  exact ⟨(X.subtype.comp I.symm.toLinearMap).mkContinuous C hb,fun v => ⟨(I.symm v).prop,he v⟩,
    fun x hx => ⟨I ⟨x,hx⟩,congrArg Subtype.val (I.symm_apply_apply ⟨x,hx⟩)⟩⟩

omit [CompleteSpace V] in
/-- A bounded mass reconstruction and a closed graph imply closedness
of the image, so Riesz representation is available in the exact norm. -/
theorem closed {J : gradients X G →L[ℝ] H} (h : ∀ v, J v ∈ X ∧ G (J v)=v)
    (hc : ∀ (u : ℕ → H) (x : H) (z : V), (∀ n, u n ∈ X) →
      Tendsto u atTop (𝓝 x) → Tendsto (fun n => G (u n)) atTop (𝓝 z) → x ∈ X ∧ G x=z) :
    IsClosed (gradients X G : Set V) := by
  refine isClosed_of_closure_subset ?_
  intro z hz
  obtain ⟨u,hu,he⟩ := mem_closure_iff_seq_limit.mp hz
  let a (n : ℕ) : gradients X G := ⟨u n,hu n⟩
  have h₁ : CauchySeq a := by
    rw [Metric.cauchySeq_iff]
    have hh := Metric.cauchySeq_iff.mp he.cauchySeq
    exact hh
  have h₂ : CauchySeq (fun n => J (a n)) := by
    have hh := Cauchy.map h₁ J.uniformContinuous
    rw [Filter.map_map] at hh
    exact hh
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete h₂
  obtain ⟨hm,hg⟩ := hc _ x z (fun n => (h (a n)).1) hx
    (he.congr fun n => (h (a n)).2.symm)
  exact ⟨⟨x,hm⟩,hg⟩

/-- Riesz solution for any mass load on a closed gradient graph. -/
theorem operator {J : gradients X G →L[ℝ] H} (h : ∀ v, J v ∈ X ∧ G (J v)=v)
    (he : ∀ x ∈ X, ∃ v, J v=x) (hc : IsClosed (gradients X G : Set V)) :
    ∃ K : H →L[ℝ] H, ∀ x, K x ∈ X ∧ ∀ v ∈ X, ⟪G (K x),G v⟫=⟪x,v⟫ := by
  letI : CompleteSpace (gradients X G) := hc.completeSpace_coe
  refine ⟨J.comp J.adjoint,fun x => ⟨(h (J.adjoint x)).1,?_⟩⟩
  intro v hv
  rw [ContinuousLinearMap.comp_apply]
  obtain ⟨w,rfl⟩ := he v hv
  rw [(h _).2,(h _).2]
  exact J.adjoint_inner_left w x

end Stationary

end CNSAV.Domain
