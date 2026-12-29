import CNSAV.LocalAbsorption
import CNSAV.LocalLoad

/-! The same discrete dual norm controls both pairings on every regular
step of the Oseen interval. All operators below act on the given velocity
space, with its mass and stiffness inner products. -/
namespace CNSAV.LocalAbsorption
open scoped RealInnerProductSpace
open TimeWeightedEnergy LocalLoad

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The inverse Stokes test written with the mass-to-Dirichlet adjoint. -/
theorem inverse_identity (J : H ≃L[ℝ] V) (A : V ≃ₗ[ℝ] V)
    (hA : ∀ v, A v=stokesOperator J v) (w : V) : A.symm w=inverseTest J w := by
  apply A.injective
  rw [A.apply_symm_apply,hA,stokes_inverseTest]

/-- Both terms in the error energy are nonnegative. -/
theorem energy_mass (J : H ≃L[ℝ] V) (A : V ≃ₗ[ℝ] V)
    (hA : ∀ v, A v=stokesOperator J v) {C : ℝ} (hC : 0 ≤ C) (t : ℝ) (w : V) :
    t*‖w‖^2 ≤ energy A C t w := by
  rw [energy,negSq,inverse_identity J A hA,← negativeNorm_sq]
  exact le_add_of_nonneg_left (by positivity)

/-- Testing against the sum of the inverse and the weighted stage does
not require a bound for the gradient of the inverse in L⁴. -/
theorem dual_test (J : H ≃L[ℝ] V) (A : V ≃ₗ[ℝ] V)
    (hA : ∀ v, A v=stokesOperator J v) {s t C : ℝ}
    (hs : 0 < s) (hst : s < t) (hC : 0 ≤ C) (u v f : V) :
    let w := timeStage s t u v
    ⟪f,test A C s t u v⟫ ≤ negativeNorm J f*(C*negativeNorm J w+t*‖J.symm w‖) := by
  let w := timeStage s t u v
  apply (le_abs_self _).trans
  apply (pairing J f (test A C s t u v)).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [test,inverse_identity J A hA,map_add,map_smul,map_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hC,
    abs_of_nonneg (by linarith : 0 ≤ (t+s)/2),inverseTest,J.symm_apply_apply]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

/-- Weak equation to the combined one-step inequality, with only a dual
bound on the load. The scalar defect has already been included in F. -/
theorem vector_step_closure (J : H ≃L[ℝ] V) (A : V ≃ₗ[ℝ] V)
    (hA : ∀ v, A v=stokesOperator J v) {r s t μ b M C K F l : ℝ}
    (hr : 0 ≤ r) (hs : 0 < s) (hst : s < t) (hμ : 0 < μ)
    (hM : 1 ≤ M) (hs' : t ≤ M*s) (hr' : t ≤ M*r)
    (hC : 1 ≤ C) (hC' : (t+s)^2/(4*t*s) ≤ C)
    (u v z f : V)
    (momentum : ∀ x, ⟪u-v,x⟫+(t-s)*⟪A (timeStage s t u v),x⟫=(t-s)*⟪f,x⟫)
    (load : Real.sqrt t*negativeNorm J f ≤
      K*Real.sqrt t*(‖timeStage s t u v‖+‖v‖+‖z‖)+F*l)
    (coefficient : dualCost C (μ/12)*(16*M*K^2) ≤ μ/12/t+b) :
    let k := t-s
    let w := timeStage s t u v
    let E := energy A C t u
    let E₁ := energy A C s v
    let E₂ := energy A C r z
    E-E₁+(k*‖u‖^2+k*t*‖J.symm w‖^2)/4 ≤
      k*(μ/6/t+b)*(E+E₁+E₂)+2*dualCost C (μ/12)*F^2*k*l^2 := by
  have ht := hs.trans hst
  have hk := sub_nonneg.mpr hst.le
  have hC₀ : 0 ≤ C := by linarith
  have symm (x y : V) : ⟪A x,y⟫=⟪x,A y⟫ := by rw [hA,hA,stokesOperator_symmetric]
  have pos (x : V) : 0 ≤ ⟪A x,x⟫ := by rw [hA,stokesOperator_energy]; exact sq_nonneg _
  let w := timeStage s t u v
  let E := energy A C t u
  let E₁ := energy A C s v
  let E₂ := energy A C r z
  have he := energy_mass J A hA hC₀
  have hn : 0 ≤ E := (mul_nonneg ht.le (sq_nonneg _)).trans (he t u)
  have hn₁ : 0 ≤ E₁ := (mul_nonneg hs.le (sq_nonneg _)).trans (he s v)
  have hn₂ : 0 ≤ E₂ := (mul_nonneg hr (sq_nonneg _)).trans (he r z)
  have hmass := three_node_mass ht.le hM hs' hr'
    (stage_mass_sq_le hs hst u v) (he t u) (he s v) (he r z)
  have hload := weighted_load (f := negativeNorm J f) ht.le (norm_nonneg _) load hmass
  have hinv := stage_neg_sq_energy A symm pos hs hst hC₀ u v
  rw [negSq,inverse_identity J A hA,← negativeNorm_sq] at hinv
  have hinv' : negativeNorm J w^2 ≤ E+E₁+E₂ :=
    ((le_mul_of_one_le_left (sq_nonneg _) hC).trans hinv).trans (le_add_of_nonneg_right hn₂)
  have htst := velocity_step A symm pos hs hst hC' u v
    (innerSL ℝ f).toLinearMap momentum
  change E-E₁+dissipation A s t u v ≤ 2*(t-s)*⟪f,test A C s t u v⟫ at htst
  have hd := stage_dissipation_lower A pos hs hst u v
  rw [hA,stokesOperator_energy] at hd
  have hp := mul_le_mul_of_nonneg_left (dual_test J A hA hs hst hC₀ u v f)
    (show 0 ≤ 2*(t-s) by positivity)
  refine absorb ht hk hμ (add_nonneg (add_nonneg hn hn₁) hn₂) ?_ hinv' hload coefficient
  dsimp only [E,E₁,w] at htst ⊢
  linarith only [htst,hd,hp]

end CNSAV.LocalAbsorption
