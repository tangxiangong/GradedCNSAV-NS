import CNSAV.NonlinearLoad

/-! A single positive-time estimate for the two terms in the
derivative of the weak comparison. The projection consistency is
interpolated before integration, leaving two integrable singularities. -/

namespace CNSAV.Spatial
open Set Filter
open scoped RealInnerProductSpace Topology

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {K L P Q : W →L[ℝ] W} {t a s T C h : ℝ}
variable {X : Fields W} {ε A R b : ℝ}
variable {D : W →L[ℝ] W} {x y : W}

/-- Bounds for the two separate solutions at time s, before comparing
them. They are obtained below from the PDE and the Galerkin smoothing
theorem respectively. -/
structure PairAt (X : Fields W) (P D : W →L[ℝ] W) (R s : ℝ) (x y : W) : Prop where
  /-- The continuous solution is strong at positive time. -/
  reg : x ∈ X.reg
  /-- The continuous solution is solenoidal. -/
  sol : P x=x
  /-- Conformity of the discrete field. -/
  dir : y ∈ X.dir
  /-- Continuous mass. -/
  first : ‖x‖ ≤ R
  /-- Discrete mass. -/
  second : ‖y‖ ≤ R
  /-- Weighted continuous H² norm. -/
  smooth : s*X.hess x ≤ R
  /-- Weighted discrete gradient. -/
  gradient : Real.sqrt s*X.grad y ≤ R
  /-- Continuous weighted supremum. -/
  sup : Real.sqrt s*X.lp 0 x ≤ R
  /-- Projected discrete weighted supremum. -/
  projected : Real.sqrt s*X.lp 0 (D y) ≤ R

/-- Cost of comparing the continuous field with its RT projection. -/
noncomputable def fluxCost (C R : ℝ) := 2*R+C*R

/-- Constant common to the initial term, both consistency terms, the
weighted coefficient and the feedback in the scalar comparison. -/
noncomputable def comparisonFactor (ε C R : ℝ) :=
  max (max 1 (2*R)) (max (R*differenceCost C) (max (gradientCost ε C)
    (R^2*velocityCost ε C+gradientCost ε C*(2*R)*fluxCost C R)))

/-- Real upper bounds from the definition of the common comparison constant. -/
theorem comparison_bounds (ε C R : ℝ) :
    let J := comparisonFactor ε C R
    (1 ≤ J ∧ 2*R ≤ J) ∧ R*differenceCost C ≤ J ∧ gradientCost ε C ≤ J ∧
    R^2*velocityCost ε C+gradientCost ε C*(2*R)*fluxCost C R ≤ J := by
  intro J
  simpa only [comparisonFactor,max_le_iff] using (show comparisonFactor ε C R ≤ J from le_rfl)

/-- RT consistency for a strong continuous velocity using only
the ordinary stationary approximation property on regular fields. -/
theorem PairAt.consistency (p : PairAt X P D R s x y) (d : Flux X P D)
    (he : 0 < ε) (he' : ε < 1) (hh : 0 < h) (hs : 0 < s) (hc : 0 ≤ C)
    (approx : ∀ v ∈ X.reg, P v=v → ‖v-D v‖ ≤ C*h^2*X.hess v) :
    ‖x-D x‖ ≤ fluxCost C R*layer ε h s := by
  have hR := (norm_nonneg _).trans p.first
  apply layer_of_min hs hh he he' (norm_nonneg _)
  · apply (norm_sub_le _ _).trans
    unfold fluxCost
    linarith only [d.mass x,p.first,mul_nonneg hc hR]
  · have ha := mul_le_mul_of_nonneg_left (approx x p.reg p.sol) hs.le
    have hb := mul_le_mul_of_nonneg_left p.smooth (by positivity : 0 ≤ C*h^2)
    unfold fluxCost
    linarith only [ha,hb,mul_nonneg hR (sq_nonneg h)]

/-- The weighted velocity coefficient is bounded by a uniform sum
of the two interpolated mass and supremum bounds. -/
theorem PairAt.coefficient_le (p : PairAt X P D R s x y) (d : Flux X P D)
    (e : FieldEstimates X P ε C) (he : 0 < ε) (he' : ε < 1) (hs : 0 < s) :
    0 ≤ coefficient X D ε s x y ∧ coefficient X D ε s x y ≤ 2*R := by
  have hR := (norm_nonneg _).trans p.first
  have h := coefficient_bound e d he he' hs p.reg p.first p.second p.sup p.projected
  rwa [mul_assoc,complementary hR] at h

/-- Combine the two load bounds into the consistency and feedback
kernels. It applies to signed scalar pairings and also to the two
nonnegative norms of the Bochner integrands. -/
theorem comparison_arithmetic {m z F G : ℝ} (hs : 0 < s) (ht : s < t)
    (hc : 1 ≤ C) (hR : 0 ≤ R) (hh : 0 < h) (hm : 0 ≤ m) (hm' : m ≤ 2*R)
    (hz : 0 ≤ z)
    (hF : |F| ≤ R^2*s^(ε/2-1)*(velocityCost ε C*h^(2-2*ε)*(t-s)^(ε/2-1)))
    (hG : |G| ≤ gradientCost ε C*(t-s)^(ε/2-1)*s^(-(ε/2))*m*
      (z+fluxCost C R*layer ε h s)) :
    |-F-G| ≤ comparisonFactor ε C R*h^(2-2*ε)*betaKernel (ε/2) t s+
      comparisonFactor ε C R*feedback (ε/2) t s m z := by
  have hr := sub_pos.mpr ht
  have hA : 0 ≤ gradientCost ε C := by unfold gradientCost; positivity
  have hD : 0 ≤ fluxCost C R := by unfold fluxCost; positivity
  have hb : 0 ≤ betaKernel (ε/2) t s := by unfold betaKernel; positivity
  have hf : 0 ≤ feedback (ε/2) t s m z := by unfold feedback; positivity
  have hG' : |G| ≤ gradientCost ε C*feedback (ε/2) t s m z+
      gradientCost ε C*(2*R)*fluxCost C R*h^(2-2*ε)*betaKernel (ε/2) t s := by
    have h₁ := mul_le_mul_of_nonneg_left hm'
      (show 0 ≤ gradientCost ε C*fluxCost C R*h^(2-2*ε)*betaKernel (ε/2) t s by positivity)
    have h₂ := congrArg (fun q => gradientCost ε C*(t-s)^(ε/2-1)*m*fluxCost C R*q)
      (layer_shift hs ε h)
    unfold feedback betaKernel at *
    linarith only [hG,h₁,h₂]
  have caps := comparison_bounds ε C R
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    caps.2.2.2 (Real.rpow_nonneg hh.le (2-2*ε))) hb
  have h₂ := mul_le_mul_of_nonneg_right caps.2.2.1 hf
  apply (abs_sub _ _).trans
  rw [abs_neg]
  unfold betaKernel at *
  linarith only [hF,hG',h₁,h₂]

/-- Combined consistency and feedback bound on the derivative of the
backward pairing at any interior integration time s. -/
theorem spatial_step [CompleteSpace W] (p : ContinuousStokes X K P C) (q : Conforming X L Q)
    (u : Heat K P) (v : Heat L Q) (e : FieldEstimates X P ε C) (d : Flux X P D)
    (he : 0 < ε) (he' : ε < 1) (hh : 0 < h) (stationary : ‖K-L‖ ≤ C*h^2)
    (approx : ∀ w ∈ X.reg, P w=w → ‖w-D w‖ ≤ C*h^2*X.hess w)
    (hs : 0 < s) (ht : s < t) (r : PairAt X P D R s x y) {z : W} (hz : ‖z‖ ≤ 1) :
    let H := comparisonFactor ε C R
    |-⟪X.adv (D y) y,(u.E (t-s)-v.E (t-s)) z⟫-⟪X.adv x x-X.adv (D y) y,u.E (t-s) z⟫| ≤
      H*h^(2-2*ε)*betaKernel (ε/2) t s+
      H*feedback (ε/2) t s (coefficient X D ε s x y) ‖x-y‖ := by
  have hR := (norm_nonneg _).trans r.first
  have hc := zero_le_one.trans e.one
  have hr := sub_pos.mpr ht
  obtain ⟨h₁,_,h₂⟩ := linear_difference p q u v e he he' hh stationary hr hz
  obtain ⟨h₃,h₄⟩ := p.gradient u e he he' hr hz
  have hD := r.consistency d he he' hh hs hc approx
  have hm := r.coefficient_le d e he he' hs
  exact comparison_arithmetic hs ht e.one hR hh hm.1 hm.2 (norm_nonneg _)
    (transport_load e d he he' hs hR r.dir r.second r.projected r.gradient h₁ h₂)
    (transport_error e d hs r.reg r.sol r.dir h₃ h₄ hD)

end CNSAV.Spatial
