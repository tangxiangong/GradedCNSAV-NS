import CNSAV.Galerkin

namespace CNSAV
open scoped RealInnerProductSpace
variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The stiffness form pulled back to the mass copy of the discrete space. -/
noncomputable def stiffnessForm (J : H ≃L[ℝ] V) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v => ⟪J.symm u,J.symm v⟫)
    (by intros; simp [inner_add_left]) (by intros; simp [real_inner_smul_left])
    (by intros; simp [inner_add_right]) (by intros; simp [real_inner_smul_right])

/-- The trilinear convection form tested in the same discrete mass space. -/
noncomputable def convectionForm (J : H ≃L[ℝ] V) (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H) :
    V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v => ((b (J.symm u) (J.symm v)).comp J.symm.toContinuousLinearMap).toLinearMap)
    (by intros; ext z; simp) (by intros; ext z; simp)
    (by intros; ext z; simp) (by intros; ext z; simp)

/-- The diagonal stiffness form recovers the squared Dirichlet norm. -/
theorem stiffnessForm_norm (J : H ≃L[ℝ] V) (u : V) :
    stiffnessForm J u u=‖J.symm u‖^2 := real_inner_self_eq_norm_sq _

end CNSAV
