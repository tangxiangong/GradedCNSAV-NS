import CNSAV.QuasiOptimal

/-! Stationary Stokes regularity and elementary P1 approximation.
Both are statements about the continuous solution or about interpolation
in the full trial spaces. Neither assumes any estimate on a Ritz or
mass projection. -/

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

/-- Mean-zero H¹ pressures and their norm. -/
structure Pressures (Q : Type*) [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] where
  /-- Pressure regularity and normalization. -/
  space : Submodule ℝ Q
  /-- First-order norm, used only on the regular pressure space. -/
  cost : Q → ℝ
  /-- Nonnegativity of the norm. -/
  nonneg : ∀ q, 0 ≤ cost q
  /-- The zero pressure has zero norm. -/
  zero : cost 0=0

variable {Y : Pressures Q} {f : W}

/-- The stationary weak equation on all no-slip velocities, for an
arbitrary L² force f. -/
def Weak (F : Forms X P M Q) (z : W) (π : Q) (f : W) :=
  ∀ v ∈ X.dir, ⟪F.grad z,F.grad v⟫=⟪f,v⟫+⟪π,F.div v⟫

/-- Classical stationary Stokes facts in a convex polygon, with the
regularity estimate of Kellogg and Osborn (1976). -/
structure Elliptic (F : Forms X P M Q) (Y : Pressures Q) (K : W →L[ℝ] W) (A : ℝ) : Prop where
  /-- Helmholtz projection and inverse Stokes operator. -/
  inverse : Inverse K P
  /-- Positive regularity constant, enlarged to at least one. -/
  one : 1 ≤ A
  /-- Dirichlet H² regularity. -/
  domain : ∀ f, K f ∈ X.reg
  /-- Mixed equation and joint regularity for arbitrary ambient forces. -/
  regular : ∀ f, ∃ π ∈ Y.space, Weak F (K f) π f ∧ X.hess (K f)+Y.cost π ≤ A*‖f‖

/-- Piecewise linear approximation in the full velocity and pressure
spaces. The approximants need not obey a divergence constraint. -/
structure LinearApprox (E : Pair F J ι) (Y : Pressures Q) (h A : ℝ) : Prop where
  /-- Gradient accuracy for the regular velocity. -/
  velocity : ∀ z ∈ X.reg, ∃ y ∈ E.vel, ‖F.grad (z-y)‖ ≤ A*h*X.hess z
  /-- First order mass accuracy for a pressure of order one. -/
  pressure : ∀ π ∈ Y.space, ∃ q ∈ E.pres, ‖π-q‖ ≤ A*h*Y.cost π

/-- Integration by parts against any no-slip velocity when the input
is H². The representing force is the negative vector Laplacian. -/
def Green (F : Forms X P M Q) (A : ℝ) :=
  ∀ z ∈ X.reg, ∃ f, Weak F z 0 f ∧ ‖f‖ ≤ A*X.hess z

/-- Basic uniform mesh data for the mixed approximation analysis. -/
structure MeshEstimates (E : Pair F J ι) (Y : Pressures Q) (h A : ℝ) : Prop extends
    LinearApprox E Y h A where
  /-- Nonzero mesh diameter. -/
  pos : 0 < h
  /-- Uniform mixed inf-sup constant. -/
  stable : Stable E A
  /-- Polynomial inverse inequality in gradient norm. -/
  inverse : ∀ v, h*‖J.symm v‖ ≤ A*‖v‖

/-- Continuous Stokes estimates used by the spatial comparison, with
any common upper constant C. -/
theorem Elliptic.continuous (a : Elliptic F Y K A) (hC : A ≤ C) : ContinuousStokes X K P C := by
  refine ⟨a.inverse,a.domain,fun x => ?_,fun x => ?_⟩
  · obtain ⟨π,_,_,h⟩ := a.regular x
    exact ((le_add_of_nonneg_right (Y.nonneg π)).trans h).trans
      (mul_le_mul_of_nonneg_right hC (norm_nonneg x))
  · obtain ⟨π,_,he,_⟩ := a.regular x
    have hd := X.regular (a.domain x)
    rw [← F.norm _ hd,← real_inner_self_eq_norm_sq,he _ hd,F.zero _ hd (a.inverse.range x),
      inner_zero_right,add_zero,real_inner_comm]

/-- The velocity and pressure errors in the duality argument enter
with opposite force and divergence pairings. -/
theorem Mixed.duality (r : Mixed E z π w q) {ζ : Q} (he : Weak F f ζ (z-ι w))
    (zero : F.div f=0) {v : W} (hv : v ∈ E.vel) {q₀ : Q} (hq : q₀ ∈ E.pres) :
    ‖z-ι w‖^2=⟪F.grad (z-ι w),F.grad (f-v)⟫-⟪π-q,F.div (f-v)⟫-
      ⟪ζ-q₀,F.div (z-ι w)⟫ := by
  have h := he _ r.error_dir
  rw [real_inner_self_eq_norm_sq,real_inner_comm (F.grad (z-ι w))] at h
  rw [map_sub F.grad f v,inner_sub_right,r.orthogonal v hv,map_sub F.div f v,
    inner_sub_right,zero,inner_zero_right,inner_sub_left ζ,r.divergence hq]
  linarith only [h]

/-- Explicit estimate for testing the primal error against a regular
dual pair and arbitrary conforming approximants. -/
theorem Mixed.duality_bound (r : Mixed E z π w q) (hf : f ∈ X.dir) (hs : P f=f)
    {ζ : Q} (he : Weak F f ζ (z-ι w)) {v : W} (hv : v ∈ E.vel)
    {q₀ : Q} (hq : q₀ ∈ E.pres) :
    ‖z-ι w‖^2 ≤ 2*(‖F.grad (z-ι w)‖+‖π-q‖)*(‖F.grad (f-v)‖+‖ζ-q₀‖) := by
  have h := r.duality he (F.zero _ hf hs) hv hq
  have h₁ := real_inner_le_norm (F.grad (z-ι w)) (F.grad (f-v))
  have h₂ := (abs_le.mp ((abs_real_inner_le_norm (π-q) (F.div (f-v))).trans
    (mul_le_mul_of_nonneg_left (F.trace _ (X.dir.sub_mem hf (E.dir hv))) (norm_nonneg _)))).1
  have h₃ := (abs_le.mp ((abs_real_inner_le_norm (ζ-q₀) (F.div (z-ι w))).trans
    (mul_le_mul_of_nonneg_left (F.trace _ r.error_dir) (norm_nonneg _)))).1
  linarith only [h,h₁,h₂,h₃,mul_nonneg (norm_nonneg (π-q)) (norm_nonneg (ζ-q₀)),
    mul_nonneg (norm_nonneg (F.grad (z-ι w))) (norm_nonneg (F.grad (f-v)))]

end CNSAV.FEM
