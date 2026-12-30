import CNSAV.Solvability

/-! Linearity of the coupled SAV stage problem and the two different Schur formulas. -/

namespace CNSAV
open scoped RealInnerProductSpace
variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {c d γ β θ ϑ k ν s prev : ℝ} {old G u P a w : V} {J : H ≃L[ℝ] V}
    {L : V →ₗ[ℝ] V}

/-- For fixed convective data the two left-hand sides form a linear
map on the velocity and scalar product space. -/
noncomputable def stageSystem (L : V →ₗ[ℝ] V) (c d γ β : ℝ) (G : V) :
    V × ℝ →ₗ[ℝ] V × ℝ where
  toFun x := (L x.1+(c*β*x.2) • G,(1+d*γ)*x.2-d*β*⟪G,x.1⟫)
  map_add' x y := by
    apply Prod.ext
    · simp only [Prod.fst_add,Prod.snd_add,map_add]
      module
    · simp only [Prod.fst_add,Prod.snd_add,inner_add_right]
      ring
  map_smul' a x := by
    apply Prod.ext
    · simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,RingHom.id_apply,map_smul]
      module
    · simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,RingHom.id_apply,real_inner_smul_right]
      ring

/-- The known right-hand side consists only of the old endpoints. -/
theorem stageSystem_iff (z : V × ℝ) :
    stageSystem L c d γ β G z=(old,prev) ↔ StageEquations L c d γ β old G prev z := by
  rw [Prod.ext_iff]
  change L z.1+(c*β*z.2) • G=old ∧ (1+d*γ)*z.2-d*β*⟪G,z.1⟫=prev ↔ _
  exact and_congr_right (fun _ => by constructor <;> intro h <;> linarith only [h])

/-- Invertibility holds at every positive step irrespective of scale. -/
theorem stageSystem_bijective [FiniteDimensional ℝ V] (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hγ : 0 ≤ γ) (pos : ∀ v, ‖v‖^2 ≤ ⟪L v,v⟫) (G : V) (β : ℝ) :
    Function.Bijective (stageSystem L c d γ β G) := by
  have hs : Function.Surjective (stageSystem L c d γ β G) := by
    rintro ⟨old,prev⟩
    obtain ⟨z,hz,_⟩ := unique_stage L c d γ β prev old G hc hd hγ pos
    exact ⟨z,(stageSystem_iff z).mpr hz⟩
  exact ⟨LinearMap.injective_iff_surjective.mpr hs,hs⟩

/-- During prediction the velocity response to the preceding solution
is recovered from P and w, so only one Stokes solve is needed. -/
theorem predicted_elimination (hc : 0 ≤ c) (hd : 0 ≤ d) (hγ : 0 ≤ γ)
    (pos : ∀ v, ‖v‖^2 ≤ ⟪L v,v⟫) (inj : Function.Injective L)
    (hp : L P+c • G=old) (hw : L w=G) (hg : ⟪G,P⟫=0)
    {z : V × ℝ} (h : StageEquations L c d γ β old G prev z) :
    0 < 1+d*γ+c*d*β^2*⟪G,w⟫ ∧
    z.2=(prev+c*d*β*⟪G,w⟫)/(1+d*γ+c*d*β^2*⟪G,w⟫) ∧
    z.1=P+(c*(1-β*z.2)) • w := by
  have ha : L (P+c • w)=old := by rw [map_add,map_smul,hw,hp]
  obtain ⟨h₁,h₂⟩ := (sav_elimination _ _ _ _ _ _ _ _ _ _ hc hd hγ pos inj ha hw z).mp h
  have h₃ := pos w
  rw [hw] at h₃
  have h₄ := (sq_nonneg _).trans h₃
  refine ⟨by positivity,?_,?_⟩
  · rw [inner_add_right,hg,real_inner_smul_right,zero_add] at h₁
    rw [h₁]
    ring
  · rw [h₂]
    module

end CNSAV
