import CNSAV.BackwardTest
import CNSAV.SpatialPowers

/-! Function-space interface for the spatial comparison. Reciprocals of
Lebesgue exponents are recorded in the two-dimensional normalization 2/q.
All product bounds below concern ordinary fields and not projected
nonlinear error terms. -/

namespace CNSAV.Spatial
open Set Filter
open scoped RealInnerProductSpace Topology

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {K L P Q : W →L[ℝ] W} {t a s T C h : ℝ}

/-- Ambient function spaces and norm measurements in a mass Hilbert
space. The Sobolev functions used below have zero Dirichlet trace. -/
structure Fields (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] where
  /-- H¹ with zero trace. -/
  dir : Submodule ℝ W
  /-- H² intersected with the Dirichlet subspace. -/
  reg : Submodule ℝ W
  /-- Essentially bounded fields. -/
  bounded : Submodule ℝ W
  /-- Dirichlet seminorm. -/
  grad : W → ℝ
  /-- Full H² norm. -/
  hess : W → ℝ
  /-- Velocity Lq norm at index 2/q, including index zero for infinity. -/
  lp : ℝ → W → ℝ
  /-- Gradient Lq norm at index 2/q. -/
  gp : ℝ → W → ℝ
  /-- Dirichlet velocities with gradient in Lq at index 2/q.
  Norm inequalities with a gradient on the right require membership. -/
  gfinite : ℝ → Submodule ℝ W
  /-- Unprojected directional derivative (x·∇)y. -/
  adv : W → W → W
  /-- Strong fields are Dirichlet fields. -/
  regular : reg ≤ dir
  /-- The two-dimensional H² embedding. -/
  finite : reg ≤ bounded
  /-- Nonnegativity of the Dirichlet norm. -/
  grad_nonneg : ∀ x, 0 ≤ grad x
  /-- Nonnegativity of the strong norm. -/
  hess_nonneg : ∀ x, 0 ≤ hess x
  /-- Nonnegativity of the velocity norm. -/
  lp_nonneg : ∀ θ x, 0 ≤ lp θ x
  /-- Nonnegativity of the gradient norm. -/
  gp_nonneg : ∀ θ x, 0 ≤ gp θ x
  /-- Triangle inequality on Dirichlet fields. -/
  grad_sub : ∀ x ∈ dir, ∀ y ∈ dir, grad (x-y) ≤ grad x+grad y
  /-- Subadditivity of the gradient on the Dirichlet space. -/
  grad_add : ∀ x ∈ dir, ∀ y ∈ dir, grad (x+y) ≤ grad x+grad y
  /-- Triangle inequality on strong fields. -/
  hess_sub : ∀ x ∈ reg, ∀ y ∈ reg, hess (x-y) ≤ hess x+hess y
  /-- Triangle inequality in the supremum norm. -/
  sup_add : ∀ x ∈ bounded, ∀ y ∈ bounded, lp 0 (x+y) ≤ lp 0 x+lp 0 y
  /-- Linearity of the transport in its advecting argument. -/
  adv_sub : ∀ x ∈ bounded, ∀ y ∈ bounded, ∀ z ∈ dir, adv (x-y) z=adv x z-adv y z

/-- Classical spatial inequalities used for the convolution estimates.
Here ε is fixed in (0,1/2). The two orientations of Hölder after
integration by parts allow an L² error in either factor. -/
structure FieldEstimates (X : Fields W) (P : W →L[ℝ] W) (ε C : ℝ) : Prop where
  /-- Common upper constant. -/
  one : 1 ≤ C
  /-- Interpolation of L² and the essential supremum. -/
  interpolate : ∀ x ∈ X.bounded, ∀ r : ℝ, 0 < r → r < 1 →
    X.lp r x ≤ ‖x‖^r*(X.lp 0 x)^(1-r)
  /-- Two-dimensional Gagliardo–Nirenberg for the velocity. -/
  velocity : ∀ x ∈ X.dir, X.lp (1-ε) x ≤ C*‖x‖^(1-ε)*(X.grad x)^ε
  /-- Two-dimensional Gagliardo–Nirenberg for the gradient. -/
  gradient : ∀ x ∈ X.reg, X.gp ε x ≤ C*(X.hess x)^(1-ε)*(X.grad x)^ε
  /-- Agmon inequality for a strong Dirichlet field. -/
  agmon : ∀ x ∈ X.reg, (X.lp 0 x)^2 ≤ C*‖x‖*X.hess x
  /-- First-order interpolation for strong Dirichlet fields. -/
  first : ∀ x ∈ X.reg, (X.grad x)^2 ≤ C*‖x‖*X.hess x
  /-- Hölder with finite-exponent advecting and test fields. -/
  test : ∀ x ∈ X.bounded, ∀ y ∈ X.dir, ∀ z ∈ X.dir,
    |⟪X.adv x y,z⟫| ≤ X.lp ε x*X.grad y*X.lp (1-ε) z
  /-- Hölder with a mass error in the advecting field. -/
  left : ∀ x ∈ X.bounded, ∀ y ∈ X.reg, ∀ z ∈ X.dir,
    |⟪X.adv x y,z⟫| ≤ ‖x‖*X.gp ε y*X.lp (1-ε) z
  /-- Hölder with a mass error in the transported field. -/
  right : ∀ x ∈ X.bounded, ∀ y ∈ X.reg, ∀ z : W,
    |⟪X.adv x y,z⟫| ≤ X.lp (1-ε) x*X.gp ε y*‖z‖
  /-- Weak integration by parts for a solenoidal advector of zero
  normal trace, tested on two Dirichlet fields. -/
  skew : ∀ x ∈ X.bounded, P x=x → ∀ y ∈ X.dir, ∀ z ∈ X.dir,
    ⟪X.adv x y,z⟫= -⟪X.adv x z,y⟫

/-- Properties of the stationary continuous Stokes solution. The
right-hand side is an arbitrary mass force. -/
structure ContinuousStokes (X : Fields W) (K P : W →L[ℝ] W) (C : ℝ) : Prop where
  /-- Inverse and orthogonal Helmholtz projection. -/
  inverse : Inverse K P
  /-- Regularity up to the polygon boundary. -/
  domain : ∀ x, K x ∈ X.reg
  /-- Convex polygon regularity constant. -/
  regularity : ∀ x, X.hess (K x) ≤ C*‖x‖
  /-- Stokes testing identity. -/
  test : ∀ x, (X.grad (K x))^2=⟪K x,x⟫

/-- Either Stokes inverse has a conforming range and the same
energy identity. Only the continuous range is required to be H². -/
structure Conforming (X : Fields W) (K P : W →L[ℝ] W) : Prop where
  /-- Orthogonal projection and symmetric nonnegative inverse. -/
  inverse : Inverse K P
  /-- Conforming Dirichlet range. -/
  domain : ∀ x, K x ∈ X.dir
  /-- Stokes testing identity. -/
  test : ∀ x, (X.grad (K x))^2=⟪K x,x⟫

variable {X : Fields W}

/-- The continuous Stokes inverse takes values in the conforming space. -/
theorem ContinuousStokes.conforming (hs : ContinuousStokes X K P C) : Conforming X K P :=
  ⟨hs.inverse,fun x => X.regular (hs.domain x),hs.test⟩

/-- The discrete inverse has the same testing identity by its
realization in the mass space. -/
theorem discrete_conforming [CompleteSpace W] {H V : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
    (J : H ≃L[ℝ] V) (ι : V →ₗᵢ[ℝ] W) (dir : ∀ v, ι v ∈ X.dir)
    (grad : ∀ v, X.grad (ι v)=‖J.symm v‖) :
    Conforming X (discrete J ι) (ambient ι) := by
  refine ⟨discrete_inverse J ι,fun x => dir _,?_⟩
  intro x
  rw [discrete_pair,real_inner_self_eq_norm_sq]
  exact congrArg (fun a => a^2) (grad (solve J ι x))

end CNSAV.Spatial
