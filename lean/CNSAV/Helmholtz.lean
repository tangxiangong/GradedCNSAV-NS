import CNSAV.SobolevCouples

/-! Helmholtz regularity in the full H¹ space. A Dirichlet Poisson
solve recovers the solenoidal part. The remaining potential is
normalized by its mean, not by a boundary value. -/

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
variable {F : Forms X P M Q} {S : Sobolev W} {f : W}

/-- Differential operators and scalar spaces in the stream-function
construction. The H² space does not have a boundary condition. -/
structure ScalarOps (W Q : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] where
  /-- Full scalar H² space. -/
  second : ClassNorm Q
  /-- H² functions with zero mean. -/
  normalized : Submodule ℝ Q
  /-- H² functions with zero trace. -/
  boundary : Submodule ℝ Q
  /-- Scalar gradient. -/
  grad : Q →ₗ[ℝ] W
  /-- Rotated gradient, in the orientation giving positive Laplacian. -/
  rot : Q →ₗ[ℝ] W
  /-- Scalar curl of a vector field. -/
  curl : W →ₗ[ℝ] Q
  /-- Scalar Laplacian. -/
  lap : Q →ₗ[ℝ] Q

/-- Classical continuous inputs on a bounded simply connected convex
polygon. None of the estimates concerns a projected field. -/
structure Stream (F : Forms X P M Q) (S : Sobolev W) (O : ScalarOps W Q) (A : ℝ) : Prop where
  /-- Continuous curl from H¹ to L². -/
  curl : ∀ v ∈ S.first.space, ‖O.curl v‖ ≤ 2*S.first.size v
  /-- Dirichlet Poisson H² regularity, Grisvard (2011), Chapter 3. -/
  poisson : ∀ g, ∃ ψ ∈ O.boundary, O.lap ψ=g ∧ O.second.size ψ ≤ A*‖g‖
  /-- Differentiation and the zero-boundary stream function. -/
  rotate : ∀ ψ ∈ O.boundary, O.rot ψ ∈ S.first.space ∧
    S.first.size (O.rot ψ) ≤ 2*O.second.size ψ ∧
    O.curl (O.rot ψ)=O.lap ψ ∧ P (O.rot ψ)=O.rot ψ
  /-- Sobolev Poincaré lemma on the simply connected domain and the
  scalar Poincaré inequality after removal of the mean. -/
  potential : ∀ g ∈ S.first.space, O.curl g=0 →
    ∃ φ ∈ O.normalized, O.grad φ=g ∧ O.second.size φ ≤ A*S.first.size g
  /-- Gradient orthogonality for the continuous Helmholtz projection. -/
  orthogonal : ∀ φ ∈ O.normalized, P (O.grad φ)=0
  /-- Integration by parts with a zero-trace velocity. -/
  parts : ∀ φ ∈ O.normalized, ∀ v ∈ X.dir, ⟪O.grad φ,v⟫= -⟪φ,F.div v⟫

/-- Second-order mass approximation of regular mean-zero pressures. -/
def PotentialApprox (E : Pair F J ι) (O : ScalarOps W Q) (h A : ℝ) : Prop :=
  ∀ φ ∈ O.normalized, ∃ q ∈ E.pres, ‖φ-q‖ ≤ A*h^2*O.second.size φ

/-- A coefficient for the mean-zero Helmholtz potential in H². -/
noncomputable def potentialCost (A : ℝ) := A*(1+4*A)

variable {O : ScalarOps W Q}

/-- The solenoidal part of an H¹ field is H¹, even though the
tangential boundary condition may be lost. The potential is H². -/
theorem Stream.split (h : Stream F S O A) (ha : 0 ≤ A) (hf : f ∈ S.first.space) :
    P f ∈ S.first.space ∧ S.first.size (P f) ≤ 4*A*S.first.size f ∧
    ∃ φ ∈ O.normalized, f-P f=O.grad φ ∧ O.second.size φ ≤ potentialCost A*S.first.size f := by
  obtain ⟨ψ,hψ,he,hp⟩ := h.poisson (O.curl f)
  obtain ⟨hg,hg',hc,hs⟩ := h.rotate ψ hψ
  have h₁ : S.first.size (O.rot ψ) ≤ 4*A*S.first.size f := by
    linarith only [hg',hp,mul_le_mul_of_nonneg_left (h.curl f hf) ha]
  obtain ⟨φ,hφ,hgφ,hb⟩ := h.potential _ (S.first.space.sub_mem hf hg)
    (by rw [map_sub,hc,he,sub_self])
  have h₂ := h.orthogonal φ hφ
  rw [hgφ,map_sub,hs,sub_eq_zero] at h₂
  rw [h₂]
  refine ⟨hg,h₁,φ,hφ,hgφ.symm,?_⟩
  have hm := S.first.sub hf hg
  unfold potentialCost
  exact (hb.trans (mul_le_mul_of_nonneg_left (hm.trans (add_le_add le_rfl h₁)) ha)).trans_eq
    (by ring)

/-- Orthogonality gives unit mass bound for the complementary
Helmholtz projection as well. -/
theorem complement (p : Inverse K P) (x : W) : ‖x-P x‖ ≤ ‖x‖ := by
  have h := p.orthogonal x (P x)
  rw [p.project,real_inner_self_eq_norm_sq] at h
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq_real]
  linarith only [h,sq_nonneg ‖P x‖]

end CNSAV.FEM
