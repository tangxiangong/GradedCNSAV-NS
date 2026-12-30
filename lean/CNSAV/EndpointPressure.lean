import CNSAV.MixedResidual
import CNSAV.EndpointStages

/-! Pressure-compatible elimination with the discrete divergence constraint enforced directly at velocity endpoints. -/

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
    {u a a₀ : V} {β : ℝ}

/-- Orthogonal mass projection is exactly the initial saddle-point
solve with a unique pressure multiplier. -/
theorem Pair.initial_balance (b : Stable E A) (f : W) :
    ∃! p, E.Balance 0 (project ι f) 0 (-f) p := by
  rw [Pair.balance_iff b]
  simp

/-- Lift a stage equation with full velocity load to mixed coordinates
after reconstructing the endpoint. The pressure is scaled by k. -/
theorem Pair.endpoint_balance (b : Stable E A) (hθ : 0 < θ)
    (h : stokesShift J 1 (θ*k) v+(θ*k) • project ι f=u) :
    ∃! p, E.Balance k (endpoint θ v u-u) v (k • f) p := by
  rw [Pair.balance_iff b,map_smul]
  exact (endpoint_equation hθ _ _ _ _ _).mp h

/-- Second response with the full convection load, including its
pressure. The shift is the stage weight times the step length. -/
theorem Pair.load_balance (b : Stable E A) (h : stokesShift J 1 c w=project ι f) :
    ∃! q, E.Balance c w w (-f) q := by
  rw [Pair.balance_iff b,map_neg,← sub_eq_add_neg,sub_eq_zero]
  simpa only [stokesShift,LinearMap.add_apply,LinearMap.id_apply,LinearMap.smul_apply,
    ContinuousLinearMap.coe_coe,mul_one] using h

omit [CompleteSpace W] [CompleteSpace H] [CompleteSpace V] [CompleteSpace Q] in
/-- Reconstruction of the first response during prediction, including
its pressure multiplier. The factor on the full endpoint is k. -/
theorem Pair.Balance.reconstruct
    (hp : E.Balance k (x-u) (stage θ x u) (k • f) p)
    (hw : E.Balance (θ*k) w w (-f) q) :
    E.Balance k (x+k • w-u) (stage θ (x+k • w) u) 0 (p+k • q) := by
  have h := hp.combine hw (r := k) (s := θ*k) rfl
  rw [add_sub_right_comm,show stage θ (x+k • w) u=stage θ x u+(θ*k) • w by
    unfold stage; module]
  simpa only [smul_neg,add_neg_cancel,sub_add_eq_add_sub] using h

omit [CompleteSpace W] [CompleteSpace H] [CompleteSpace V] [CompleteSpace Q] in
/-- The corrected endpoint solves the full mixed momentum equation.
Dividing the first multiplier by k restores the physical pressure. -/
theorem Pair.Balance.correct (hk : 0 < k)
    (ha : E.Balance k (a₀-u) (stage θ a₀ u) 0 p)
    (hw : E.Balance (θ*k) w w (-f) q) (β : ℝ) :
    let z := a₀-(k*β) • w
    E.Balance k (z-u) (stage θ z u) ((k*β) • f) (k • (k⁻¹ • p-β • q)) := by
  intro z
  have h := ha.combine hw (r := -(k*β)) (s := θ*(-(k*β))) (by ring)
  have h₁ : z-u=a₀-u+(-(k*β)) • w := by unfold z; module
  have h₂ : stage θ z u=stage θ a₀ u+(θ*(-(k*β))) • w := by unfold z stage; module
  rw [h₁,h₂,smul_sub,smul_inv_smul₀ hk.ne',← mul_smul,sub_eq_add_neg p,← neg_smul]
  simpa only [smul_neg,neg_smul,neg_neg,zero_add] using h

omit [CompleteSpace W] [CompleteSpace H] [CompleteSpace V] [CompleteSpace Q] in
/-- Uniqueness of the physical pressure after removal of the
nonzero step factor in the saddle-point equation. -/
theorem Pair.Balance.physical_unique (b : Stable E A) (hk : 0 < k)
    (h : E.Balance k x v f (k • p)) :
    ∃! q, E.Balance k x v f (k • q) :=
  ⟨p,h,fun _ hq => smul_right_injective Q hk.ne' (Pair.Balance.unique b hq h)⟩

end CNSAV.FEM
