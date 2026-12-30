import CNSAV.JointEmbedding

/-! Discrete Agmon and weak estimates, including the uniform
constant that enters every order of Galerkin smoothing. -/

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

/-- Interpolation through order p distributes exactly one half
of the total weight to each endpoint of the interval [0,2]. -/
theorem balanced_exponents {x y b p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 ≤ b)
    (hp : 1 < p) (hq : p < 2) :
    x^(1-1/p)*(b*(x^(1-p/2)*y^(p/2)))^(1/p) =
      b^(1/p)*Real.sqrt x*Real.sqrt y := by
  have hv := zero_lt_one.trans hp
  have h₁ : 0 ≤ 1-1/p := sub_nonneg.mpr ((div_le_one hv).mpr hp.le)
  have h₂ : 0 ≤ 1-p/2 := by linarith
  have h₃ : 0 ≤ (1-p/2)*(1/p) := by positivity
  rw [Real.mul_rpow hb (by positivity),Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hx,← Real.rpow_mul hy,show p/2*(1/p)=1/2 by field_simp,
    mul_left_comm,mul_assoc,← mul_assoc (x^(1-1/p)),← Real.rpow_add_of_nonneg hx h₁ h₃,
    show 1-1/p+(1-p/2)*(1/p)=1/2 by field_simp; ring,← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow]

/-- Constant in the squared joint Agmon estimate. -/
noncomputable def agmonCost (r A : ℝ) :=
  (jointCost r A*Real.sqrt (normal r)^(1/(1+r)))^2

/-- Uniform coefficient for the full collection of low-order
spatial estimates used in the evolution arguments. -/
noncomputable def velocityCost (r A : ℝ) :=
  max 1 (max (agmonCost r A) (((rtGN (1/2) A*A)^2)^2))


variable [CompleteSpace W] [CompleteSpace H] [CompleteSpace V]
    [FiniteDimensional ℝ V] [CompleteSpace Q]

variable (m : MeshAnalysis E Y O K D L mesh e S B r)
    (g : Galerkin X P D ι J G Z) (d : DomainBounds X S r A)
include m g d

/-- The joint L∞ and gradient estimate for discretely solenoidal
velocities, with the actual projected advector. -/
theorem MeshAnalysis.agmon (v : V) :
    (Z v)^2 ≤ agmonCost r A*‖v‖*‖stokesOperator J v‖ := by
  have ha := zero_lt_one.trans_le m.elliptic.one
  have hu := jointCost_nonneg ha r
  have h₁ : 1 < 1+r := by linarith [m.exponent.1]
  have h₂ : 1+r < 2 := by linarith [m.exponent.2]
  have hc := Scale.convex J 0 2 (show 0 < 1-(1+r)/2 by linarith)
    (show 0 < (1+r)/2 by linarith) (by ring) v
  rw [show (1-(1+r)/2)*0+(1+r)/2*2=1+r by ring,power_zero,power_two] at hc
  have he := m.joint g d v
  rw [norm_fractional,mul_assoc] at he
  have hh := Real.rpow_le_rpow (show 0 ≤ Real.sqrt (normal r)*‖power J (1+r) v‖ by positivity)
    (mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg _))
    (show 0 ≤ 1/(1+r) by have := m.exponent.1; positivity)
  have h := he.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hh (by positivity)) hu)
  rw [balanced_exponents (norm_nonneg _) (norm_nonneg _) (Real.sqrt_nonneg _) h₁ h₂] at h
  have hs := pow_le_pow_left₀ (apply_nonneg Z v) h 2
  simp only [mul_pow,Real.sq_sqrt (norm_nonneg _)] at hs
  exact hs.trans_eq (by unfold agmonCost; ring)

/-- All six norm estimates in the low-order velocity interface
from the finite elements and the ordinary embeddings. -/
theorem MeshAnalysis.velocity (hc : velocityCost r A ≤ C) : VelocityEstimates J G Z C := by
  obtain ⟨hone,hag,hw⟩ : 1 ≤ C ∧ agmonCost r A ≤ C ∧ ((rtGN (1/2) A*A)^2)^2 ≤ C :=
    by simpa only [velocityCost,max_le_iff] using hc
  refine ⟨hone,g.gradient,?_,?_,?_,g.mass m.adv,?_⟩
  · intro v
    exact (m.agmon g d v).trans (by gcongr)
  · intro v w
    exact (m.toRTData.endpoints g m.adv v w).trans ((min_le_right _ _).trans
      (mul_le_mul_of_nonneg_right (g.sup v) (norm_nonneg _)))
  · intro v w
    exact (m.toRTData.endpoints g m.adv v w).trans ((min_le_left _ _).trans
      (mul_le_mul_of_nonneg_left (g.first w) (norm_nonneg _)))
  · intro v w
    have h := Real.sqrt_le_sqrt hw
    rw [Real.sqrt_sq (sq_nonneg _)] at h
    exact (m.toRTData.weak g m.adv m.four v w).trans (by gcongr)

end CNSAV.FEM
