import CNSAV.EndpointPressure

/-! Algebra of the two mixed velocity solves and the pressure correction at a weighted endpoint. -/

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

/-- Reconstruction in all mixed unknowns on the prediction interval.
Given the second response and the ordinary first response, the Oseen
equation determines the latter, also in pressure coordinates. -/
theorem Pair.recover (b : Stable E A) (hθ : 0 < θ)
    (hv : stokesShift J 1 (θ*k) v+(θ*k) • project ι f=u)
    (he : a=v+(θ*k) • w)
    (ha : E.Balance k (endpoint θ a u-u) a 0 p)
    (hw : E.Balance (θ*k) w w (-f) q) :
    ∃ y r, stage θ y u=v ∧ E.Balance k (y-u) v (k • f) r ∧
      endpoint θ a u=y+k • w ∧ p=r+k • q := by
  obtain ⟨r,hr,_⟩ := Pair.endpoint_balance b hθ hv
  have hy := stage_endpoint hθ v u
  let y := endpoint θ v u
  have hy' : stage θ y u=v := hy
  have hz : endpoint θ a u=y+k • w := by rw [he,endpoint_add hθ]
  refine ⟨y,r,hy,hr,hz,?_⟩
  have h : E.Balance k (y-u) (stage θ y u) (k • f) r := by rw [hy']; exact hr
  have d := h.reconstruct hw
  rw [← hz,stage_endpoint hθ] at d
  exact Pair.Balance.unique b ha d

omit [CompleteSpace W] [CompleteSpace H] [CompleteSpace V] [CompleteSpace Q] in
/-- Recover the endpoint after applying the scalar correction to
the stage. The factor is k times the convection coefficient. -/
theorem corrected_endpoint (hθ : 0 < θ)
    (he : stage θ x u=a-((θ*k)*β) • w) :
    x=endpoint θ a u-(k*β) • w := by
  rw [← endpoint_stage hθ x u,he,sub_eq_add_neg,← neg_smul,
    show -(θ*k*β)=θ*(-(k*β)) by ring,endpoint_add hθ,neg_smul,sub_eq_add_neg]

omit [CompleteSpace W] [CompleteSpace H] [CompleteSpace V] [CompleteSpace Q] in
/-- The endpoint satisfies the mixed equation with pressure
p/k minus the convection coefficient times q. -/
theorem Pair.pressure_correction (b : Stable E A) (hθ : 0 < θ) (hk : 0 < k)
    (he : stage θ x u=a-((θ*k)*β) • w)
    (ha : E.Balance k (endpoint θ a u-u) a 0 p)
    (hw : E.Balance (θ*k) w w (-f) q) :
    E.Balance k (x-u) (stage θ x u) ((k*β) • f) (k • (k⁻¹ • p-β • q)) ∧
      ∃! r, E.Balance k (x-u) (stage θ x u) ((k*β) • f) (k • r) := by
  have ha' : E.Balance k (endpoint θ a u-u) (stage θ (endpoint θ a u) u) 0 p := by
    rw [stage_endpoint hθ]
    exact ha
  rw [corrected_endpoint hθ he]
  have hm := ha'.correct hk hw β
  exact ⟨hm,Pair.Balance.physical_unique b hk hm⟩

end CNSAV.FEM
