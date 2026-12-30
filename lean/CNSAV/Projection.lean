import CNSAV.RitzBounds

/-! The discrete solenoidal mass projection. Inverse inequalities
are applied only to differences of discrete velocities. The force
used in the mixed problem need not be solenoidal. -/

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
variable {z : W} {π q : Q} {w : V}
variable {Y : Pressures Q} (a : Elliptic F Y K A) (m : MeshEstimates E Y h A)
variable [CompleteSpace H] [CompleteSpace V]

include m

/-- The gradient inverse inequality bounds a discrete Stokes image
with one derivative on each side. -/
theorem MeshEstimates.image (ha : 0 ≤ A) (v : V) :
    h*‖stokesOperator J v‖ ≤ A*‖J.symm v‖ := by
  rcases (norm_nonneg (stokesOperator J v)).eq_or_lt with hz|hz
  · rw [← hz,mul_zero]; positivity
  apply le_of_mul_le_mul_right _ hz
  have he := real_inner_le_norm (J.symm v) (J.symm (stokesOperator J v))
  rw [← test_stokesOperator,real_inner_self_eq_norm_sq] at he
  linarith only [mul_le_mul_of_nonneg_left he m.pos.le,
    mul_le_mul_of_nonneg_left (m.inverse (stokesOperator J v)) (norm_nonneg (J.symm v))]

/-- Two powers of the mesh size absorb the stiffness in the mass norm. -/
theorem MeshEstimates.image_mass (ha : 0 ≤ A) (v : V) :
    h^2*‖stokesOperator J v‖ ≤ A^2*‖v‖ := by
  linarith only [mul_le_mul_of_nonneg_left (m.image ha v) m.pos.le,
    mul_le_mul_of_nonneg_left (m.inverse v) ha]

variable [CompleteSpace W]

omit [CompleteSpace H] in
/-- Transfer a conforming approximation to the mass projection,
keeping the mass and weighted gradient terms. -/
theorem MeshEstimates.transfer (hz : z ∈ X.dir) (ha : 0 ≤ A) (w : V) :
    ‖z-ambient ι z‖+h*X.grad (z-ambient ι z) ≤
    (1+A)*(‖z-ι w‖+h*X.grad (z-ι w)) := by
  have ht := m.pos
  have h₁ := project_mass ι (z-ι w)
  rw [map_sub,project_embed,norm_sub_rev] at h₁
  have h₂ := (m.inverse _).trans (mul_le_mul_of_nonneg_left h₁ ha)
  have h₃ := X.grad_add _ (X.dir.sub_mem hz (E.conforming w)) _ (E.conforming (w-project ι z))
  rw [E.grad,map_sub,sub_add_sub_cancel] at h₃
  change X.grad (z-ambient ι z) ≤ _ at h₃
  linarith only [best ι z w,h₂,mul_le_mul_of_nonneg_left h₃ ht.le,
    mul_nonneg (mul_nonneg ha ht.le) (X.grad_nonneg (z-ι w))]

/-- The coefficient obtained by transferring the mixed estimates. -/
noncomputable def projectionCost (A : ℝ) := (1+A)*ritzCost A

/-- Stiffness cost of a regular solenoidal projection. -/
noncomputable def imageCost (A : ℝ) := A+A^2*ritzCost A

variable [CompleteSpace Q] [FiniteDimensional ℝ V]
include a

/-- First-order mass approximation of a solenoidal Dirichlet field. -/
theorem projection_rough (hz : z ∈ X.dir) (hs : P z=z) :
    ‖z-ambient ι z‖+h*X.grad (z-ambient ι z) ≤ projectionCost A*h*X.grad z := by
  have ha := zero_le_one.trans a.one
  obtain ⟨v,r⟩ := E.ritz hz hs 0
  have he := r.rough a m
  rw [norm_zero,add_zero] at he
  exact ((m.transfer hz ha v).trans (mul_le_mul_of_nonneg_left he (by positivity))).trans_eq
    (by unfold projectionCost; ring)

/-- H¹ stability on the continuous no-slip solenoidal space. -/
theorem projection_stable (hz : z ∈ X.dir) (hs : P z=z) :
    ‖J.symm (project ι z)‖ ≤ (1+projectionCost A)*X.grad z := by
  have he := projection_rough a m hz hs
  have ht := m.pos
  have h₁ := norm_sub_le_norm_sub_add_norm_sub (F.grad (ι (project ι z))) (F.grad z) 0
  rw [sub_zero,sub_zero,norm_sub_rev,← map_sub,E.gradient,F.norm z hz,
    F.norm _ (X.dir.sub_mem hz (E.conforming _))] at h₁
  change _ ≤ X.grad (z-ambient ι z)+_ at h₁
  apply le_of_mul_le_mul_left _ ht
  linarith only [mul_le_mul_of_nonneg_left h₁ ht.le,he,norm_nonneg (z-ambient ι z)]

/-- Optimal approximation of a strong solenoidal field. -/
theorem projection_strong (hz : z ∈ X.reg) (hs : P z=z) :
    ‖z-ambient ι z‖+h*X.grad (z-ambient ι z) ≤ projectionCost A*h^2*X.hess z := by
  have ha := zero_le_one.trans a.one
  obtain ⟨v,r⟩ := E.ritz (X.regular hz) hs 0
  have he := r.strong a m hz Y.space.zero_mem
  rw [Y.zero,add_zero] at he
  exact ((m.transfer (X.regular hz) ha v).trans
    (mul_le_mul_of_nonneg_left he (by positivity))).trans_eq (by unfold projectionCost; ring)

/-- A uniform discrete Stokes image for the projection of a fixed
strong field, by applying the inverse estimate to a discrete difference. -/
theorem projection_image (green : Green F A) (hz : z ∈ X.reg) (hs : P z=z) :
    ‖stokesOperator J (project ι z)‖ ≤ imageCost A*X.hess z := by
  obtain ⟨x,hx,hf⟩ := green z hz
  obtain ⟨v,r⟩ := E.ritz (X.regular hz) hs 0
  have ha := zero_le_one.trans a.one
  have ht := m.pos
  have h₁ := (le_add_of_nonneg_right (mul_nonneg ht.le (X.grad_nonneg _))).trans
    (r.strong a m hz Y.space.zero_mem)
  rw [Y.zero,add_zero] at h₁
  have h₂ := project_mass ι (z-ι v)
  rw [map_sub,project_embed] at h₂
  have h₃ := (m.image_mass ha (project ι z-v)).trans
    (mul_le_mul_of_nonneg_left (h₂.trans h₁) (sq_nonneg _))
  have h₄ : ‖stokesOperator J (project ι z-v)‖ ≤ A^2*ritzCost A*X.hess z := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
    linarith only [h₃]
  rw [map_sub] at h₄
  have h₅ := norm_sub_le_norm_sub_add_norm_sub (stokesOperator J (project ι z))
    (stokesOperator J v) 0
  rw [sub_zero,sub_zero] at h₅
  apply h₅.trans
  rw [r.image hx] at h₄ ⊢
  exact (add_le_add h₄ ((project_mass ι x).trans hf)).trans_eq (by unfold imageCost; ring)

end CNSAV.FEM
