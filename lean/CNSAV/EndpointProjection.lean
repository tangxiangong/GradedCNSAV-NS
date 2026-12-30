import CNSAV.EndpointRule

/-! Recovery of the projected weighted SAV step and of its physical pressure from the two endpoint solves. -/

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
namespace Pair.EndpointSolve
variable {u a₀ : V} {s z d γ β : ℝ} {layer : Prop}
    (b : E.EndpointSolve θ k d γ β u v y f s z layer a₀ w p q)
include b

/-- On both sides of the switch the first response satisfies the
same mixed equation. During prediction this follows by cancellation
of the two full convection loads. -/
theorem first : E.Balance k (a₀-u) (stage θ a₀ u) 0 p := by
  by_cases he : layer
  · obtain ⟨y₀,r,rfl,hy,h₁,h₂⟩ := b.early he
    rw [h₁,h₂]
    exact hy.reconstruct b.second
  · exact b.late he

/-- The pressure multiplier correction is valid on the entire mixed
test space and determines the unique physical pressure. -/
theorem pressure (st : Stable E A) (hθ : 0 < θ) (hk : 0 < k) :
    E.Balance k (v-u) (stage θ v u) ((k*(β*z)) • f) (k • (k⁻¹ • p-(β*z) • q)) ∧
    ∃! r, E.Balance k (v-u) (stage θ v u) ((k*(β*z)) • f) (k • r) := by
  have he : stage θ v u=stage θ a₀ u-((θ*k)*(β*z)) • w := by
    rw [b.update,stage,stage]
    module
  apply Pair.pressure_correction st hθ hk he _ b.second
  rw [endpoint_stage hθ]
  exact b.first

variable [CompleteSpace W] [CompleteSpace H] [CompleteSpace V]

/-- Project the Oseen endpoint equation on the predicted segment. -/
theorem predictor (hθ : 0 < θ) (he : layer) :
    stokesShift J 1 (θ*k) y+(θ*k) • project ι f=u := by
  obtain ⟨y₀,r,rfl,h,_,_⟩ := b.early he
  rw [endpoint_equation hθ,endpoint_stage hθ,← map_smul (project ι)]
  exact h.projected

/-- This response has the prescribed shifted Stokes right-hand side. -/
theorem response : stokesShift J 1 (θ*k) w=project ι f := by
  have h := b.second.projected
  rw [map_neg,← sub_eq_add_neg,sub_eq_zero] at h
  simpa only [stokesShift,LinearMap.add_apply,LinearMap.id_apply,LinearMap.smul_apply,
    ContinuousLinearMap.coe_coe,mul_one] using h

/-- The regular and rescaled formulas agree at any step of the
physical computation, including a vanishing convection response. -/
theorem scaled (hθ : 0 < θ) (hk : 0 < k) (hd : 0 < d) (hγ : 0 ≤ γ) (hb : 0 < β) :
    Coefficients (θ*k) d γ β s ⟪f,ι (stage θ a₀ u)⟫ ⟪f,ι w⟫ z := by
  apply coefficients (mul_pos hθ hk) hd hγ hb _ b.scalar
  rw [← project_test]
  exact (stokesShift_response_pairing J (mul_pos hθ hk).le zero_le_one b.response).1

/-- Both equations of the linear stage system follow solely from
the mixed solves, the Schur formula and the endpoint update. -/
theorem system (hθ : 0 < θ) (hk : 0 < k) (hd : 0 < d) (hγ : 0 ≤ γ) :
    StageEquations (stokesShift J 1 (θ*k)) (θ*k) d γ β u (project ι f) s
      (stage θ v u,z) := by
  have hc := (mul_pos hθ hk).le
  have ha : stokesShift J 1 (θ*k) (stage θ a₀ u)=u := by
    have h := b.first.projected
    have h₁ := endpoint_equation hθ u (stage θ a₀ u) 0 k J
    rw [smul_zero,add_zero,endpoint_stage hθ,smul_zero,add_zero] at h₁
    rw [h₁]
    rwa [map_zero,add_zero] at h
  apply (sav_elimination _ _ _ _ _ _ _ _ _ _ hc hd.le hγ
    (stokesShift_coercive J hc zero_le_one) (stokesShift_injective J hc zero_le_one)
    ha b.response _).mpr
  constructor
  · rw [project_test,project_test]
    exact b.scalar
  · dsimp only
    rw [b.update,stage,stage]
    module

/-- Test the recovered predictor with the projected velocity load. -/
theorem projected_predictor (hθ : 0 < θ) (he : layer) {G : V} (hf : project ι f=G) :
    stokesShift J 1 (θ*k) y+(θ*k) • G=u := by
  subst G
  exact b.predictor hθ he

/-- The projected stage equations with the prescribed convection load. -/
theorem projected_system (hθ : 0 < θ) (hk : 0 < k) (hd : 0 < d) (hγ : 0 ≤ γ)
    {G : V} (hf : project ι f=G) :
    StageEquations (stokesShift J 1 (θ*k)) (θ*k) d γ β u G s (stage θ v u,z) := by
  subst G
  exact b.system hθ hk hd hγ

end Pair.EndpointSolve

end CNSAV.FEM
