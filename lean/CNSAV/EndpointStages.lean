import CNSAV.LinearResolution

/-! Reconstruction of endpoints from stages and equivalence of the scaled scalar response in exact arithmetic. -/

namespace CNSAV
open scoped RealInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {θ k c d β γ s a g G : ℝ} {u v p w : V}

/-- Recover the endpoint from a weighted stage v and the old value u. -/
noncomputable def endpoint (θ : ℝ) (v u : V) := θ⁻¹ • (v-(1-θ) • u)

/-- Reaveraging the reconstructed endpoint recovers the supplied stage. -/
theorem stage_endpoint (hθ : 0 < θ) (v u : V) : stage θ (endpoint θ v u) u=v := by
  rw [stage,endpoint,smul_inv_smul₀ hθ.ne',sub_add_cancel]

/-- The endpoint is unchanged by averaging and reconstruction. -/
theorem endpoint_stage (hθ : 0 < θ) (v u : V) : endpoint θ (stage θ v u) u=v := by
  rw [endpoint,stage,add_sub_cancel_right,inv_smul_smul₀ hθ.ne']

/-- A correction by the weighted step at the stage is a correction
by the whole step at the endpoint. -/
theorem endpoint_add (hθ : 0 < θ) (v w u : V) (k : ℝ) :
    endpoint θ (v+(θ*k) • w) u=endpoint θ v u+k • w := by
  rw [endpoint,add_sub_right_comm,smul_add,← mul_smul,inv_mul_cancel_left₀ hθ.ne']
  rfl

/-- The next scalar is either the stage itself or the reflection of
the preceding value in the arithmetic midpoint. -/
theorem scalar_endpoint (S : ℕ → ℝ) (n : ℕ) :
    let z := scalarStage (savWeight n) (S (n+1)) (S n)
    S (n+1)=if n < 2 then z else 2*z-S n := by
  simp only [scalarStage,savWeight]
  split <;> ring

/-- Rescaling the Schur equation by the two positive exponential
weights gives all three quantities of the scaled implementation.
The formula also applies at zero second response pairing. -/
theorem scaled_schur (hc : 0 < c) (hd : 0 < d) (hb : 0 < β) (hγ : 0 ≤ γ)
    (hg : 0 ≤ g) (s a : ℝ) :
    let ρ := c*β
    let σ := d*β
    let D := 1+d*γ
    let z := (s+σ*a)/(D+ρ*σ*g)
    let q := (s/σ+a)/(D/ρ/σ+g)
    0 < D/ρ/σ+g ∧ q/ρ=z ∧ q=ρ*z ∧ q/c=β*z ∧
      (g=0 → z=(s+σ*a)/D) := by
  intro ρ σ D z q
  have hr : 0 < ρ := mul_pos hc hb
  have hs : 0 < σ := mul_pos hd hb
  have hD : 0 < D := by unfold D; positivity
  have hq : q=ρ*z := by
    unfold q z
    have h₁ : 0 < D/ρ/σ+g := by positivity
    have h₂ : 0 < D+ρ*σ*g := by positivity
    field_simp
  refine ⟨by positivity,by rw [hq,mul_div_cancel_left₀ _ hr.ne'],hq,?_,?_⟩
  · rw [hq]
    unfold ρ
    field_simp
  · intro he
    simp [z,he]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [CompleteSpace V] {J : H ≃L[ℝ] V}

/-- The stage shifted equation and the endpoint equation are the
same linear system after an invertible change of variables. -/
theorem endpoint_equation (hθ : 0 < θ) (u p w : V) (k : ℝ) (J : H ≃L[ℝ] V) :
    stokesShift J 1 (θ*k) p+(θ*k) • w=u ↔
      endpoint θ p u-u+k • stokesOperator J p+k • w=0 := by
  have he : θ • (endpoint θ p u-u+k • stokesOperator J p+k • w)=
      stokesShift J 1 (θ*k) p+(θ*k) • w-u := by
    change _=p+((θ*k)*1) • stokesOperator J p+(θ*k) • w-u
    rw [smul_add,smul_add,smul_sub,endpoint,smul_inv_smul₀ hθ.ne']
    module
  rw [← sub_eq_zero,← he,smul_eq_zero]
  simp [hθ.ne']

end CNSAV
