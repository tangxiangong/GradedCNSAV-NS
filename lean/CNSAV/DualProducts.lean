import CNSAV.ErrorEquation
import CNSAV.Convection
import CNSAV.DiscreteInitial

/-! The dual error bound with the two original supremum coefficients kept separate. -/

namespace CNSAV.Paper
open scoped RealInnerProductSpace BigOperators
open LocalLoad DiscreteInitial

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {N n cut : ℕ} {t : ℕ → ℝ} {τ α K R C p γ a b ρ δ ε : ℝ}
    {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {Z : Seminorm ℝ V}
    {L D : V →ₗ[ℝ] V} {u₀ : V} {u : ℝ → V} {U P : ℕ → V} {S : ℕ → ℝ}

/-- Cost of the consistency error, two old endpoints and the Oseen
correction. The parameters are the velocity product constant, patch
bound, extrapolation factor, SAV deviation coefficient and initial budget. -/
noncomputable def residualCost (K A F Q R : ℝ) :=
  max (max 1 F) (max (A+Q*(R+1)) (K*A^2+A))

/-- Estimate the actual five terms in the predicted residual. The
coefficient a bounds transport by Y, while b bounds the mass-dual
product against the integral mean M. Neither is assumed small. -/
theorem dual_products (J : H ≃L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] V)
    (W X M Y v F : V) {s χ l ξ A H₀ Q : ℝ}
    (hs : 0 < s) (hl : 0 ≤ l) (hξ : 0 ≤ ξ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hQ : 0 ≤ Q) (hχ : |χ| ≤ Q*l) (hv : ‖v‖ ≤ R+1)
    (hF : Real.sqrt s*negativeNorm J (F-B M M) ≤ (K*A^2+A)*l)
    (hX : ‖X-M‖ ≤ A*l) (hY : ‖Y-M‖ ≤ H₀*ξ+A*l)
    (left : ∀ w, negativeNorm J (B Y w) ≤ a*‖w‖)
    (right : ∀ w, negativeNorm J (B w M) ≤ ‖w‖*b) :
    let D := residualCost K A H₀ Q R
    negativeNorm J ((F-B M M)-B Y W-B Y (X-M)-B (Y-M) M-χ • B Y v) ≤
      D*(a+b)*(‖W‖+ξ+l)+D*l/Real.sqrt s := by
  intro D
  have caps : (1 ≤ D ∧ H₀ ≤ D) ∧ (A+Q*(R+1) ≤ D ∧ K*A^2+A ≤ D) :=
    by simpa only [residualCost,max_le_iff] using (show residualCost K A H₀ Q R ≤ D from le_rfl)
  have hA : A ≤ D := (le_add_of_nonneg_right (mul_nonneg hQ
    ((norm_nonneg _).trans hv))).trans caps.2.1
  have hp : 0 ≤ D := zero_le_one.trans caps.1.1
  have hn : negativeNorm J (F-B M M) ≤ D*l/Real.sqrt s := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hs),mul_comm]
    exact hF.trans (mul_le_mul_of_nonneg_right caps.2.2 hl)
  have h₁ : ‖W‖+A*l+Q*l*(R+1) ≤ D*(‖W‖+ξ+l) := by
    linarith only [mul_le_mul_of_nonneg_right caps.1.1 (norm_nonneg W),
      mul_nonneg hp hξ,mul_le_mul_of_nonneg_right caps.2.1 hl]
  have h₂ : H₀*ξ+A*l ≤ D*(‖W‖+ξ+l) := by
    linarith only [mul_nonneg hp (norm_nonneg W),mul_le_mul_of_nonneg_right caps.1.2 hξ,
      mul_le_mul_of_nonneg_right hA hl]
  have h₃ := (left (X-M)).trans (mul_le_mul_of_nonneg_left hX ha)
  have h₄ := (right (Y-M)).trans (mul_le_mul_of_nonneg_right hY hb)
  have h₅ := mul_le_mul hχ ((left v).trans (mul_le_mul_of_nonneg_left hv ha))
    (show 0 ≤ negativeNorm J (B Y v) from norm_nonneg _) (mul_nonneg hQ hl)
  let E := F-B M M
  let X₁ := E-B Y W
  let X₂ := X₁-B Y (X-M)
  let X₃ := X₂-B (Y-M) M
  have h := negative_sub J X₃ (χ • B Y v)
  rw [negative_smul] at h
  apply h.trans
  apply (add_le_add (negative_sub J X₂ (B (Y-M) M)) h₅).trans
  apply (add_le_add (add_le_add (negative_sub J X₁ (B Y (X-M))) h₄) le_rfl).trans
  apply (add_le_add (add_le_add (add_le_add (negative_sub J E (B Y W)) h₃) le_rfl) le_rfl).trans
  dsimp only [E]
  linarith only [hn,left W,mul_le_mul_of_nonneg_left h₁ ha,mul_le_mul_of_nonneg_right h₂ hb]

end CNSAV.Paper
