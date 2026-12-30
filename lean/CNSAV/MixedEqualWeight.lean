import CNSAV.EndpointPressure

/-! Lifting the unpredicted SAV balance to the full velocity and pressure spaces. -/

namespace CNSAV.FEM
open Spatial
open scoped RealInnerProductSpace

variable {W M Q H V : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {X : Fields W} {K P : W →L[ℝ] W} {J : H ≃L[ℝ] V} {ι : V →ₗᵢ[ℝ] W}
    {C A h : ℝ}
variable {F : Forms X P M Q} {E : Pair F J ι}
    {p q : Q} {x y v w : V} {f g : W} {θ k c : ℝ}

variable [CompleteSpace W] [CompleteSpace H] [CompleteSpace V] [CompleteSpace Q]
    {γ β s s₀ : ℝ} {u : V}

/-- For an ambient load f and equal stage weights, projection gives
exactly the two SAV equations. The converse recovers a physical pressure
with step factor k for the full velocity equation. Only positivity of
the step is needed for this equivalence. -/
theorem Pair.equal_weight_step (E : Pair F J ι) (hk : 0 < k) :
    Step θ θ k 1 γ β (stokesOperator J).toLinearMap (project ι f) v u s s₀ ↔
    ∃ p, E.Balance k (v-u) (stage θ v u) ((k*β*scalarStage θ s s₀) • f) (k • p) ∧
      s-s₀+k*γ*scalarStage θ s s₀=k*β*⟪f,ι (stage θ v u)⟫ := by
  constructor
  · intro z
    have hm := z.momentum
    simp only [mul_one,ContinuousLinearMap.coe_coe] at hm
    rw [← map_smul (project ι)] at hm
    obtain ⟨q,hq⟩ := E.balance hm
    exact ⟨k⁻¹ • q,by rw [smul_inv_smul₀ hk.ne']; exact hq,by rw [← project_test]; exact z.scalar⟩
  · rintro ⟨p,hp,hs⟩
    have hp' := hp.projected
    rw [map_smul] at hp'
    exact ⟨by rw [mul_one]; exact hp',by rw [project_test]; exact hs⟩

/-- The initial mixed projection in existence form. The pressure
normalization is unique when the mesh also satisfies inf-sup. -/
theorem Pair.mass_iff (E : Pair F J ι) :
    (∃ p, E.Balance 0 u 0 (-f) p) ↔ u=project ι f := by
  constructor
  · rintro ⟨p,hp⟩
    simpa only [zero_smul,add_zero,map_neg,← sub_eq_add_neg,sub_eq_zero] using hp.projected
  · intro h
    exact E.balance (by rw [h,zero_smul,add_zero,map_neg,add_neg_cancel])

end CNSAV.FEM
