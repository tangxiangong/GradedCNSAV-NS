import CNSAV.SpatialStep
import CNSAV.HeatExistence

/-! The nonlinear comparison theorem from the two actual equations,
the stationary error and the elementary regularity of each solution.
The test direction is chosen only at the observation time. -/

namespace CNSAV.Spatial
open Set Filter
open scoped RealInnerProductSpace Topology

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {K L P Q : W →L[ℝ] W} {t a s T C h : ℝ}
variable {X : Fields W} {ε A R b : ℝ}
variable {D : W →L[ℝ] W} {x : W} {u v : ℝ → W}

/-- The short-time tolerance for each weighted supremum norm. -/
noncomputable def supTolerance (ε C R : ℝ) :=
  (smallLevel (ε/2) (comparisonFactor ε C R)/(2*R^(1-ε)))^(1/ε)

/-- Positive tolerance and its normalization for velocity interpolation. -/
theorem supTolerance_spec (he : 0 < ε) (hR : 0 < R) (C : ℝ) :
    0 < supTolerance ε C R ∧
    2*R^(1-ε)*(supTolerance ε C R)^ε=smallLevel (ε/2) (comparisonFactor ε C R) := by
  have hc := zero_lt_one.trans_le (comparison_bounds ε C R).1.1
  have hβ := ProbabilityTheory.beta_pos (half_pos he) (half_pos he)
  have hd : 0 < smallLevel (ε/2) (comparisonFactor ε C R) := by unfold smallLevel; positivity
  unfold supTolerance
  exact ⟨by positivity,by rw [← Real.rpow_mul (by positivity),
    one_div_mul_cancel he.ne',Real.rpow_one,mul_div_cancel₀ _ (by positivity)]⟩

/-- A unit-ball test attaining the mass norm, including at a zero error. -/
theorem norm_direction (x : W) : ∃ y : W, ‖y‖ ≤ 1 ∧ ⟪x,y⟫=‖x‖ := by
  by_cases h : x=0
  · exact ⟨0,by simp,by simp [h]⟩
  have hx := norm_pos_iff.mpr h
  refine ⟨‖x‖⁻¹ • x,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hx.ne']
  · rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp

/-- Continuous unprojected convection along a velocity curve. -/
noncomputable def continuousLoad (X : Fields W) (u : ℝ → W) (s : ℝ) := X.adv (u s) (u s)

/-- Unprojected convection of the actual RT-advected discrete velocity. -/
noncomputable def discreteLoad (X : Fields W) (D : W →L[ℝ] W) (v : ℝ → W) (s : ℝ) :=
  X.adv (D (v s)) (v s)

variable (p : ContinuousStokes X K P C) (q : Conforming X L Q)
    (e : FieldEstimates X P ε C) (d : Flux X P D)
    (he : 0 < ε) (he' : ε < 1/2) (hh : 0 < h) (stationary : ‖K-L‖ ≤ C*h^2)
    (approx : ∀ w ∈ X.reg, P w=w → ‖w-D w‖ ≤ C*h^2*X.hess w)
    (mx : ‖x‖ ≤ R) (f : Motion K P x T u (continuousLoad X u))
    (g : Motion L Q x T v (discreteLoad X D v))
    (reg : ∀ s ∈ Ioc 0 T, PairAt X P D R s (u s) (v s))
include p q e d he he' hh stationary approx mx f g reg

/-- Derive the comparison trace from the two weak equations and
stationary spatial estimates. The projections at zero are eliminated
separately in the two pairings. -/
theorem spatial_trace [CompleteSpace W] (a₁ : Heat K P) (a₂ : Heat L Q) (ht : t ∈ Ioc 0 T) :
    ComparisonTrace (ε/2) (comparisonFactor ε C R) (h^(2-2*ε))
      (fun s => coefficient X D ε s (u s) (v s)) (fun s => ‖u s-v s‖) t := by
  obtain ⟨y,hy,hat⟩ := norm_direction (u t-v t)
  have hε : ε < 1 := by linarith
  have hc := zero_le_one.trans e.one
  have h₀ := (linear_difference p q a₁ a₂ e he hε hh stationary ht.1 hy).2.1
  refine ⟨fun s => pairing u a₁ t y s-pairing v a₂ t y s,
    (f.pair_cont a₁ ht.2 y).sub (g.pair_cont a₂ ht.2 y),?_,?_,?_⟩
  · dsimp only
    rw [f.pair_top p.inverse a₁ ht,g.pair_top q.inverse a₂ ht,← inner_sub_left,hat]
  · dsimp only
    rw [f.pair_zero p.inverse a₁ ht.1,g.pair_zero q.inverse a₂ ht.1,← inner_sub_right]
    have ht' := ht.1
    have hR := (norm_nonneg _).trans mx
    have h₁ := mul_le_mul mx h₀ (norm_nonneg _) hR
    rw [show 2*(ε/2)-1=ε-1 by ring]
    apply (abs_real_inner_le_norm _ _).trans
    apply h₁.trans
    rw [layer,← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (comparison_bounds ε C R).2.1 (by positivity)) (by positivity)
  · intro s hs
    exact ⟨_,compare_derivative p.inverse a₁ f q.inverse a₂ g ht.2 hs y,
      spatial_step p q a₁ a₂ e d he hε hh stationary approx hs.1 hs.2
        (reg s ⟨hs.1,hs.2.le.trans ht.2⟩) hy⟩

/-- Spatial rate for an arbitrary fixed terminal time from the stationary
projection estimates and separate smoothing of the two flows. -/
theorem spatial_comparison [CompleteSpace W]
    (hR : 0 < R) (hb : 0 < b)
    (small : ∀ s ∈ Ioc 0 T, s ≤ b →
      Real.sqrt s*X.lp 0 (u s) ≤ supTolerance ε C R ∧
      Real.sqrt s*X.lp 0 (D (v s)) ≤ supTolerance ε C R)
    (ht : t ∈ Ioc 0 T) :
    ‖u t-v t‖ ≤ spaceCost (ε/2) (comparisonFactor ε C R) b T*h^(2-2*ε)*t^(-1+ε) := by
  obtain ⟨a₁⟩ := p.inverse.heat_exists
  obtain ⟨a₂⟩ := q.inverse.heat_exists
  have hε : ε < 1 := by linarith
  have hJ := zero_lt_one.trans_le (comparison_bounds ε C R).1.1
  have h₁ (r) (hr : r ∈ Ioc 0 T) := spatial_trace p q e d he he' hh stationary approx mx f g reg a₁ a₂ hr
  have hm (s : ℝ) (hs : s ∈ Ioc 0 T) :
      0 ≤ coefficient X D ε s (u s) (v s) ∧
      coefficient X D ε s (u s) (v s) ≤ comparisonFactor ε C R ∧
      (s ≤ b → coefficient X D ε s (u s) (v s) ≤ smallLevel (ε/2) (comparisonFactor ε C R)) := by
    have h := reg s hs
    have h₂ := h.coefficient_le d e he hε hs.1
    refine ⟨h₂.1,h₂.2.trans (comparison_bounds ε C R).1.2,?_⟩
    intro hsb
    obtain ⟨a,b'⟩ := small s hs hsb
    exact (coefficient_bound e d he hε hs.1 h.reg h.first h.second a b').2.trans_eq
      (supTolerance_spec he hR C).2
  have h := close_traces (half_pos he) (by linarith : 2*(ε/2) < 1) hJ hb
    (Real.rpow_nonneg hh.le (2-2*ε)) (ht.1.trans_le ht.2) (f.cont.sub g.cont).norm hm h₁ ht
  rwa [show 2*(ε/2)-1= -1+ε by ring] at h

end CNSAV.Spatial
