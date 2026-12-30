import CNSAV.FieldNorms

/-! The mixed variational spaces and the algebraic recovery of a
pressure from the discrete solenoidal equation. Unbounded linear
differential maps are extended algebraically off their domains, and
their analytic properties are used only on their actual domains. -/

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

/-- Gradient and divergence on the Dirichlet space. M is the tensor
mass space and Q the scalar mass space. -/
structure Forms (X : Fields W) (P : W →L[ℝ] W) (M Q : Type*)
    [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] where
  /-- Weak velocity gradient. -/
  grad : W →ₗ[ℝ] M
  /-- Weak velocity divergence. -/
  div : W →ₗ[ℝ] Q
  /-- Identification of the numerical Dirichlet norm. -/
  norm : ∀ v ∈ X.dir, ‖grad v‖=X.grad v
  /-- Trace bound for the two-dimensional gradient tensor. -/
  trace : ∀ v ∈ X.dir, ‖div v‖ ≤ 2*‖grad v‖
  /-- The continuous solenoidal condition implies the weak one. -/
  zero : ∀ v ∈ X.dir, P v=v → div v=0

/-- The mixed trial spaces and two representations of the discretely
solenoidal subspace, in mass and Dirichlet coordinates. -/
structure Pair (F : Forms X P M Q) (J : H ≃L[ℝ] V) (ι : V →ₗᵢ[ℝ] W) where
  /-- Conforming velocity space before eliminating the pressure. -/
  vel : Submodule ℝ W
  /-- Discrete pressure space with zero mean. -/
  pres : Submodule ℝ Q
  /-- Finite dimensionality of the pressure space. -/
  finite : FiniteDimensional ℝ pres
  /-- No-slip conformity. -/
  dir : vel ≤ X.dir
  /-- The embedded velocities are exactly the kernel of the discrete divergence. -/
  range : ∀ v, (∃ w, ι w=v) ↔ v ∈ vel ∧ ∀ q ∈ pres, ⟪q,F.div v⟫=0
  /-- Dirichlet inner product in the two sets of coordinates. -/
  test : ∀ v w, ⟪F.grad (ι v),F.grad (ι w)⟫=⟪J.symm v,J.symm w⟫

variable {F : Forms X P M Q} {E : Pair F J ι}

/-- The usual mixed inf-sup condition, using the inverse of its lower
constant. The supremum is attained in the finite-dimensional unit ball. -/
def Stable (E : Pair F J ι) (A : ℝ) : Prop :=
  ∀ q ∈ E.pres, ∃ v ∈ E.vel, ‖F.grad v‖ ≤ 1 ∧ ‖q‖ ≤ A*⟪q,F.div v⟫

/-- Inclusion in the full velocity space. -/
theorem Pair.member (E : Pair F J ι) (v : V) : ι v ∈ E.vel :=
  ((E.range _).mp ⟨v,rfl⟩).1

/-- Zero discrete divergence against every admissible pressure. -/
theorem Pair.constraint (E : Pair F J ι) (v : V) {q : Q} (hq : q ∈ E.pres) :
    ⟪q,F.div (ι v)⟫=0 := ((E.range _).mp ⟨v,rfl⟩).2 q hq

/-- Boundary condition for a discrete solenoidal velocity. -/
theorem Pair.conforming (E : Pair F J ι) (v : V) : ι v ∈ X.dir :=
  E.dir (E.member v)

/-- The gradient of a discrete velocity has the Dirichlet coordinate norm. -/
theorem Pair.gradient (E : Pair F J ι) (v : V) : ‖F.grad (ι v)‖=‖J.symm v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,E.test]

/-- Equality of the ambient and discrete Dirichlet norms. -/
theorem Pair.grad (E : Pair F J ι) (v : V) : X.grad (ι v)=‖J.symm v‖ :=
  (F.norm _ (E.conforming v)).symm.trans (E.gradient v)

/-- Linear factorization through a constraint operator. The functional
need only vanish on the kernel, so no inf-sup estimate is required. -/
theorem factor {Y Z : Type*} [AddCommGroup Y] [Module ℝ Y]
    [AddCommGroup Z] [Module ℝ Z] (B : Y →ₗ[ℝ] Z) (L : Y →ₗ[ℝ] ℝ)
    (hk : ∀ y, B y=0 → L y=0) : ∃ l : Z →ₗ[ℝ] ℝ, ∀ y, L y=l (B y) := by
  obtain ⟨g,hg⟩ := B.rangeRestrict.exists_rightInverse_of_surjective B.range_rangeRestrict
  obtain ⟨l,hl⟩ := (L.comp g).exists_extend
  refine ⟨l,fun y => ?_⟩
  have h : B (y-g (B.rangeRestrict y))=0 := by
    have h₁ : B.rangeRestrict (g (B.rangeRestrict y))=B.rangeRestrict y :=
      DFunLike.congr_fun hg _
    rw [map_sub,sub_eq_zero]
    exact congrArg Subtype.val h₁.symm
  have h₂ := hk _ h
  rw [map_sub,sub_eq_zero] at h₂
  exact h₂.trans (DFunLike.congr_fun hl (B.rangeRestrict y)).symm

variable [CompleteSpace Q]

/-- Recovery of a mixed pressure for any linear residual whose
restriction to the discrete solenoidal space vanishes. -/
theorem Pair.pressure (E : Pair F J ι) (L : W →ₗ[ℝ] ℝ) (hz : ∀ v, L (ι v)=0) :
    ∃ q ∈ E.pres, ∀ v ∈ E.vel, L v=⟪q,F.div v⟫ := by
  letI := E.finite
  let B := (project E.pres.subtypeₗᵢ).toLinearMap.comp (F.div.comp E.vel.subtype)
  have hk (y : E.vel) (hy : B y=0) : L y=0 := by
    obtain ⟨v,hv⟩ := (E.range y).mpr ⟨y.property,fun q hq => by
      rw [real_inner_comm]
      change ⟪F.div y,E.pres.subtypeₗᵢ ⟨q,hq⟩⟫=0
      rw [← project_test]
      change ⟪B y,⟨q,hq⟩⟫=0
      rw [hy,inner_zero_left]⟩
    rw [← hv,hz]
  obtain ⟨l,hl⟩ := factor B (L.comp E.vel.subtype) hk
  let q := (InnerProductSpace.toDual ℝ E.pres).symm l.toContinuousLinearMap
  refine ⟨q,q.property,?_⟩
  intro v hv
  let y : E.vel := ⟨v,hv⟩
  have he : L v=⟪q,B y⟫ := (hl y).trans
    (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := B y) (y := l.toContinuousLinearMap)).symm
  rw [he,real_inner_comm,real_inner_comm (F.div v)]
  exact project_test E.pres.subtypeₗᵢ _ _

end CNSAV.FEM
