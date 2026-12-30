import CNSAV.Lift
import CNSAV.DiscreteCouple

/-! Ordinary Sobolev interpolation on the domain and its use for the
continuous lift. The lower couple has no boundary restriction. The
upper couple uses Dirichlet velocities at both endpoints. -/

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
open Scale Set

/-- A normed class of fields in the mass space, with values of the norm
outside the class deliberately left unspecified. -/
structure ClassNorm (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] where
  /-- The class, as an algebraic subspace of the ambient mass space. -/
  space : Submodule ℝ W
  /-- Norm measurement on its natural domain. -/
  size : W → ℝ
  /-- Nonnegative measurement. -/
  nonneg : ∀ v, 0 ≤ size v
  /-- Subadditivity on the class. -/
  add : ∀ v ∈ space, ∀ w ∈ space, size (v+w) ≤ size v+size w
  /-- The norm is invariant under sign reversal. -/
  neg : ∀ v ∈ space, size (-v)=size v
  /-- The zero field has zero norm. -/
  zero : size 0=0

/-- Triangle inequality for a difference of fields in the normed class. -/
theorem ClassNorm.sub (N : ClassNorm W) {v w : W} (hv : v ∈ N.space) (hw : w ∈ N.space) :
    N.size (v-w) ≤ N.size v+N.size w := by
  have h := N.add _ hv _ (N.space.neg_mem hw)
  rwa [N.neg _ hw,← sub_eq_add_neg] at h

/-- Ordinary H¹, H^r and H^(1+r) classes for a fixed r in (0,1).
No solenoidal condition is imposed on these spaces. -/
structure Sobolev (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] where
  /-- Full H¹ space. -/
  first : ClassNorm W
  /-- Lower fractional space. -/
  low : ClassNorm W
  /-- Upper fractional space. -/
  high : ClassNorm W

/-- The pair (L²,H¹), without boundary conditions. -/
noncomputable def lowCouple (S : Sobolev W) : Couple W :=
  ⟨S.first.space,Norm.norm,S.first.size⟩

/-- The no-slip trial pair at orders one and two. -/
noncomputable def highCouple (X : Fields W) : Couple W :=
  ⟨X.reg,X.grad,X.hess⟩

/-- Real interpolation and the ordinary Sobolev embedding of order r.
The interpolation identities on a Lipschitz domain follow by extension
and restriction, see McLean (2000), Chapter 3. -/
structure Interpolation (X : Fields W) (S : Sobolev W) (r A : ℝ) : Prop where
  /-- Uniform positive constant. -/
  one : 1 ≤ A
  /-- Interpolation parameter. -/
  exponent : r ∈ Ioo (0:ℝ) 1
  /-- Poincaré for the full first-order norm. -/
  first : ∀ z ∈ X.dir, z ∈ S.first.space ∧ S.first.size z ≤ A*X.grad z
  /-- The size used at the upper endpoint controls the mass. -/
  mass : ∀ z ∈ S.first.space, ‖z‖ ≤ S.first.size z
  /-- The lower fractional norm controls the K integral. -/
  upper : ∀ z ∈ S.low.space, (lowCouple S).Budget z r (A*S.low.size z)
  /-- Finiteness of the real interpolation norm gives H^r. -/
  lower : ∀ z b, 0 ≤ b → (lowCouple S).Budget z r b →
    z ∈ S.low.space ∧ S.low.size z ≤ A*b
  /-- Interpolation between H¹ and H² for a regular Dirichlet field.
  Restricting the trials to no-slip fields increases the infimum. -/
  higher : ∀ z ∈ X.reg, ∀ b, 0 ≤ b → (highCouple X).Budget z r b →
    z ∈ S.high.space ∧ S.high.size z ≤ A*b
  /-- Two-dimensional Sobolev embedding into L^(2/(1-r)). -/
  embedding : ∀ z ∈ S.low.space, X.lp (1-r) z ≤ A*S.low.size z

variable {S : Sobolev W} {r : ℝ} {F : Forms X P M Q} {E : Pair F J ι}
    {Y : Pressures Q} (i : Interpolation X S r A) (a : Elliptic F Y K A)
    (m : MeshEstimates E Y h A)
variable [CompleteSpace W] [CompleteSpace H] [CompleteSpace V]
    [FiniteDimensional ℝ V] [CompleteSpace Q]

/-- Cost of interpolation of the continuous lifting map. -/
noncomputable def liftHighCost (A : ℝ) := A*max (liftCost A) A

include i a m

/-- The Stokes lift is bounded at order 1+r by the discrete
interpolation norm, by comparison of the two K functionals. -/
theorem lift_fractional (v : V) :
    lifting K J ι v ∈ S.high.space ∧
    S.high.size (lifting K J ι v) ≤ liftHighCost A*‖fractional J 1 r v‖ := by
  have ha := zero_lt_one.trans_le i.one
  let L := lifting K J ι
  let D := max (liftCost A) A
  have hd : 0 < D := ha.trans_le (le_max_right _ _)
  have tr : (highCouple X).Budget (L v) r (D*‖fractional J 1 r v‖) := by
    apply (budget J 1 i.exponent v).transfer hd
    intro d _ w _
    refine ⟨L w,(lift_strong a w).1,?_⟩
    rw [orders_one,Couple.cost]
    change X.grad (L v-L w)^2+d^2*X.hess (L w)^2 ≤ _
    have h₁ := (lift_first a m (v-w)).trans (mul_le_mul_of_nonneg_right
      (show liftCost A ≤ D from le_max_left _ _) (norm_nonneg _))
    have h₂ := (lift_strong (J := J) (ι := ι) a w).2.2.trans
      (mul_le_mul_of_nonneg_right (show A ≤ D from le_max_right _ _) (norm_nonneg _))
    rw [← map_sub]
    unfold L
    linarith only [pow_le_pow_left₀ (X.grad_nonneg _) h₁ 2,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (X.hess_nonneg _) h₂ 2) (sq_nonneg d)]
  obtain ⟨hm,hn⟩ := i.higher _ (lift_strong a v).1 _ (by positivity) tr
  exact ⟨hm,hn.trans_eq (mul_assoc _ _ _).symm⟩

omit [CompleteSpace W] [CompleteSpace Q] a m in
/-- The embedding of a conforming discrete velocity at any lower
fractional order is uniform in the mesh. -/
theorem discrete_low (E : Pair F J ι) (v : V) :
    X.lp (1-r) (ι v) ≤ A^3*Real.sqrt (normal r)*‖power J r v‖ := by
  have ha := zero_lt_one.trans_le i.one
  have tr : (lowCouple S).Budget (ι v) r (A*‖fractional J 0 r v‖) := by
    apply (budget J 0 i.exponent v).transfer ha
    intro d _ w _
    obtain ⟨hw,hb⟩ := i.first _ (E.conforming w)
    refine ⟨ι w,hw,?_⟩
    rw [orders_zero,Couple.cost]
    change ‖ι v-ι w‖^2+d^2*S.first.size (ι w)^2 ≤ _
    rw [← map_sub,ι.norm_map]
    rw [E.grad] at hb
    have h₁ := le_mul_of_one_le_left (norm_nonneg (v-w)) i.one
    linarith only [pow_le_pow_left₀ (norm_nonneg _) h₁ 2,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (S.first.nonneg _) hb 2) (sq_nonneg d)]
  obtain ⟨hm,hn⟩ := i.lower _ _ (by positivity) tr
  apply ((i.embedding _ hm).trans (mul_le_mul_of_nonneg_left hn ha.le)).trans_eq
  rw [norm_fractional,zero_add]
  ring

end CNSAV.FEM
