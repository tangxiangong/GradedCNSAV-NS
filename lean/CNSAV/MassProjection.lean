import CNSAV.HeatTransfer
import CNSAV.PaperData

/-! Realization of the discrete projection, inverse and energy identity
in the ambient velocity space. No inclusion of the discrete solenoidal
space in the continuous solenoidal space is required. -/

namespace CNSAV.Spatial
open Set Filter
open scoped RealInnerProductSpace Topology

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {K L P Q : W →L[ℝ] W} {t a s T C h : ℝ}
open Paper

variable [CompleteSpace W] {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {ι : V →ₗᵢ[ℝ] W}

/-- Mass projection into a discrete velocity space given by its isometry. -/
noncomputable def project (ι : V →ₗᵢ[ℝ] W) : W →L[ℝ] V :=
  ι.toContinuousLinearMap.adjoint

/-- The same projection viewed on the ambient space. -/
noncomputable def ambient (ι : V →ₗᵢ[ℝ] W) : W →L[ℝ] W :=
  ι.toContinuousLinearMap.comp (project ι)

/-- Orthogonality against a discrete mass test. -/
theorem project_test (ι : V →ₗᵢ[ℝ] W) (x : W) (v : V) :
    ⟪project ι x,v⟫=⟪x,ι v⟫ := ι.toContinuousLinearMap.adjoint_inner_left _ _

/-- Projection fixes a finite element velocity. -/
@[simp] theorem project_embed (ι : V →ₗᵢ[ℝ] W) (v : V) : project ι (ι v)=v := by
  apply ext_inner_right ℝ
  intro w
  rw [project_test,ι.inner_map_map]

/-- The ambient projection is symmetric on all square integrable fields. -/
theorem ambient_symmetric (ι : V →ₗᵢ[ℝ] W) (x y : W) :
    ⟪ambient ι x,y⟫=⟪x,ambient ι y⟫ := by
  change ⟪ι (project ι x),y⟫=⟪x,ι (project ι y)⟫
  rw [real_inner_comm,← project_test,← project_test,real_inner_comm]

/-- Best approximation, including non-solenoidal arguments. -/
theorem best (ι : V →ₗᵢ[ℝ] W) (x : W) (v : V) :
    ‖x-ambient ι x‖ ≤ ‖x-ι v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖x-ι (project ι x)‖^2 ≤ _
  have h := sq_nonneg ‖project ι x-v‖
  rw [norm_sub_sq_real] at h
  rw [norm_sub_sq_real,norm_sub_sq_real,ι.norm_map,ι.norm_map,← project_test,
    ← project_test,real_inner_self_eq_norm_sq]
  linarith only [h]

/-- Norm one bound for the projection, including the zero-dimensional case. -/
theorem project_mass (ι : V →ₗᵢ[ℝ] W) (x : W) : ‖project ι x‖ ≤ ‖x‖ := by
  have h := real_inner_le_norm x (ι (project ι x))
  rw [← project_test,real_inner_self_eq_norm_sq,ι.norm_map] at h
  nlinarith only [h,norm_nonneg x,norm_nonneg (project ι x)]

/-- Idempotence of the ambient mass projection. -/
@[simp] theorem ambient_project (ι : V →ₗᵢ[ℝ] W) (x : W) : ambient ι (ambient ι x)=ambient ι x := by
  change ι (project ι (ι (project ι x)))=_
  rw [project_embed]
  rfl

variable [FiniteDimensional ℝ V]

/-- The stationary discrete velocity for an arbitrary ambient load. -/
noncomputable def solve (J : H ≃L[ℝ] V) (ι : V →ₗᵢ[ℝ] W) : W →L[ℝ] V :=
  (stokes J).symm.toLinearMap.toContinuousLinearMap.comp (project ι)

/-- Projected discrete Stokes inverse on the ambient velocity space. -/
noncomputable def discrete (J : H ≃L[ℝ] V) (ι : V →ₗᵢ[ℝ] W) : W →L[ℝ] W :=
  ι.toContinuousLinearMap.comp (solve J ι)

/-- The inverse solves the stationary stiffness equation. -/
@[simp] theorem solve_eq (J : H ≃L[ℝ] V) (ι : V →ₗᵢ[ℝ] W) (x : W) :
    stokesOperator J (solve J ι x)=project ι x := (stokes J).apply_symm_apply _

/-- Uniqueness of a velocity with the given projected stiffness load. -/
theorem solve_unique (J : H ≃L[ℝ] V) (ι : V →ₗᵢ[ℝ] W) (x : W) (v : V)
    (hx : stokesOperator J v=project ι x) : solve J ι x=v :=
  (stokes J).injective ((solve_eq J ι x).trans hx.symm)

/-- Testing the discrete inverse gives the symmetric Dirichlet form. -/
theorem discrete_pair (J : H ≃L[ℝ] V) (ι : V →ₗᵢ[ℝ] W) (x y : W) :
    ⟪discrete J ι x,y⟫=⟪J.symm (solve J ι x),J.symm (solve J ι y)⟫ := by
  change ⟪ι (solve J ι x),y⟫=_
  rw [real_inner_comm,← project_test,← solve_eq J ι y,test_stokesOperator,real_inner_comm]

/-- All hypotheses for spectral evolution of the discrete stationary
inverse, including the exact null space. -/
theorem discrete_inverse (J : H ≃L[ℝ] V) (ι : V →ₗᵢ[ℝ] W) :
    Inverse (discrete J ι) (ambient ι) := by
  refine ⟨ambient_symmetric ι,ambient_project ι,?_,?_,?_,?_⟩
  · intro x y
    rw [discrete_pair,real_inner_comm (discrete J ι y) x,discrete_pair,real_inner_comm]
  · intro x
    rw [discrete_pair,real_inner_self_eq_norm_sq]; positivity
  · intro x
    change ι ((stokes J).symm (project ι (ι (project ι x))))=_
    rw [project_embed]; rfl
  · intro x hx
    change ι (solve J ι x)=0 at hx
    have hv := ι.injective (hx.trans (map_zero ι).symm)
    change ι (project ι x)=0
    rw [← solve_eq J ι x,hv,map_zero,map_zero]

end CNSAV.Spatial
