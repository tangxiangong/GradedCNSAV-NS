import CNSAV.RTVelocity
import CNSAV.DomainProduct

/-! Multiplicative embeddings of both discrete supremum norms
and the Dirichlet norm, with the same fractional normalization as
in the energy tests. -/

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
open Set MeasureTheory Filter Scale Paper LocalLoad
variable {Ω : Polygon} {n k : ℕ} {mesh : Triangulation Ω n h A}
    {F : Forms X P M Q} {E : Pair F J ι} {Y : Pressures Q} {D : W →L[ℝ] W}
variable {e : Element} {L : Coordinates W Q} {u v w : W}
variable {S : Sobolev W} {r : ℝ} {B : W → ℝ}
variable {O : ScalarOps W Q} {G : V →L[ℝ] V →L[ℝ] V} {Z : Seminorm ℝ V}

/-- Basic uniform mesh and ordinary function-space data. All
exponents are fixed, including the conjugate fractional order. -/
structure MeshAnalysis (E : Pair F J ι) (Y : Pressures Q) (O : ScalarOps W Q)
    (K D : W →L[ℝ] W) (L : Coordinates W Q) (mesh : Triangulation Ω n h A)
    (e : Element) (S : Sobolev W) (B : W → ℝ) (r : ℝ) : Prop extends
    RTData E Y O K D L mesh e where
  /-- Strict subcritical range for discontinuous extension. -/
  exponent : r ∈ Ioo (0:ℝ) (1/2)
  /-- Ordinary interpolation on the polygon. -/
  normsOnDomain : Interpolation X S r A
  /-- Complementary order needed for the dual load bound. -/
  lowerSpace : ∃ S', Interpolation X S' (1-r) A
  /-- Difference quotient descriptions of ordinary fractional spaces. -/
  differenceSpaces : DifferenceSpaces X L S r A
  /-- Elementwise gradients and Hessians. -/
  broken : BrokenFields mesh E L B
  /-- Zero-boundary integration by parts and Hölder estimates. -/
  adv : Advection X P
  /-- Ordinary velocity estimate at exponent four. -/
  four : VelocityGN X (1/2) A
  /-- Ordinary velocity estimate at exponent 2/r. -/
  finite : VelocityGN X r A

/-- Nonnegativity of the broken-norm embedding coefficient. -/
theorem embeddingCost_nonneg (ha : 0 < A) (r : ℝ) : 0 ≤ embeddingCost r A := by
  have hg := gapCost_pos ha
  have hb : 0 ≤ brokenCost r A := Real.sqrt_nonneg _
  unfold embeddingCost derivativeCost liftHighCost liftCost
  positivity

/-- The coefficient for all three summands, including the factor
from changing the normalized scale to the spectral power. -/
noncomputable def jointCost (r A : ℝ) :=
  2*(supCost r A*embeddingCost r A^(1/(1+r)))+
    (1+rtUniform A)*((Real.sqrt (normal r))⁻¹)^(1/(1+r))

/-- Nonnegativity of the joint embedding constant. -/
theorem jointCost_nonneg (ha : 0 < A) (r : ℝ) : 0 ≤ jointCost r A := by
  have ht := rtUniform_nonneg ha
  have he := embeddingCost_nonneg ha r
  unfold jointCost supCost traceCost
  positivity

variable [CompleteSpace W] [CompleteSpace H] [CompleteSpace V]
    [FiniteDimensional ℝ V] [CompleteSpace Q]
variable (m : MeshAnalysis E Y O K D L mesh e S B r)
    (g : Galerkin X P D ι J G Z) (d : DomainBounds X S r A)
include m

/-- The ordinary H^(1+r) bound specialized to the mixed space. -/
theorem MeshAnalysis.high (v : V) : ι v ∈ S.high.space ∧
    S.high.size (ι v) ≤ embeddingCost r A*‖fractional J 1 r v‖ :=
  high_embedding m.elliptic m.mixed m.normsOnDomain m.broken m.differenceSpaces m.exponent v

omit [CompleteSpace W] [CompleteSpace Q] [CompleteSpace H] [CompleteSpace V]
    [FiniteDimensional ℝ V] in
/-- The same domain Poincaré constant applies on the mixed kernel. -/
theorem MeshAnalysis.poincare (v : V) : ‖v‖ ≤ A*‖J.symm v‖ := by
  obtain ⟨hm,he⟩ := m.normsOnDomain.first _ (E.conforming v)
  have hp := (m.normsOnDomain.mass _ hm).trans he
  rwa [E.grad,ι.norm_map] at hp

include d

/-- The gradient factor with reciprocal exponent (1-r)/2. -/
theorem MeshAnalysis.gradient (w : V) :
    X.gp (1-r) (ι w) ≤ 2*A^2*embeddingCost r A*‖fractional J 1 r w‖ := by
  rw [mul_assoc]
  exact (d.gradient _ (E.conforming w) (m.high w).1).trans
    (mul_le_mul_of_nonneg_left (m.high w).2 (by positivity))

include g

/-- Bound the ordinary supremum norm by the continuous embedding
and the discrete-to-continuous high-order estimate. -/
theorem MeshAnalysis.sup (v : V) :
    X.lp 0 (ι v) ≤ supCost r A*embeddingCost r A^(1/(1+r))*
      ‖v‖^(1-1/(1+r))*‖fractional J 1 r v‖^(1/(1+r)) := by
  have ha := zero_lt_one.trans_le m.elliptic.one
  obtain ⟨hv,hh⟩ := m.high v
  have hr := m.exponent.1
  have hs := d.sup _ (g.dir v) (g.bounded v) hv
  rw [ι.norm_map] at hs
  have he := Real.rpow_le_rpow (S.high.nonneg _) hh (show 0 ≤ 1/(1+r) by positivity)
  rw [Real.mul_rpow (embeddingCost_nonneg ha r) (norm_nonneg _)] at he
  have hp : 0 ≤ supCost r A := by unfold supCost traceCost; positivity
  exact (hs.trans (mul_le_mul_of_nonneg_left he (by positivity))).trans_eq (by ring)

/-- The RT correction at index zero costs only a first-order norm,
which interpolates with the same exponent as the velocity supremum. -/
theorem MeshAnalysis.joint (v : V) :
    Z v ≤ jointCost r A*‖v‖^(1-1/(1+r))*‖fractional J 1 r v‖^(1/(1+r)) := by
  have ha := zero_lt_one.trans_le m.elliptic.one
  have hr := m.exponent.1
  have ht := m.toRTData.split (left_mem_Icc.mpr zero_le_one) v
  rw [Real.rpow_zero,mul_one] at ht
  have hf := Scale.first J (show 1 < 1+r by linarith) v
  rw [norm_power J 1 m.normsOnDomain.exponent,Real.mul_rpow (by positivity) (norm_nonneg _)] at hf
  have hu := rtUniform_nonneg ha
  rw [g.joint,jointCost]
  linarith only [ht,m.sup g d v,mul_le_mul_of_nonneg_left hf
    (show 0 ≤ 1+rtUniform A by positivity)]

end CNSAV.FEM
