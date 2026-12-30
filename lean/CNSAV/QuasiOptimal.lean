import CNSAV.Ritz

/-! Stability of the mixed projection from the inf-sup condition.
The proof keeps the pressure error for the subsequent duality argument.
No Stokes approximation inequality enters this step. -/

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

/-- A uniform bound for the velocity and pressure quasi-optimality factor. -/
noncomputable def mixedFactor (A : ℝ) := (5+6*A)+(1+2*A)+A*(5+6*A)

/-- Positivity of the mixed approximation factor. -/
theorem mixedFactor_pos (hA : 0 ≤ A) : 0 < mixedFactor A := by
  unfold mixedFactor
  positivity

private theorem absorb {e b d : ℝ} (hA : 0 ≤ A) (hd : 0 ≤ d)
    (pressure : b ≤ (1+2*A)*d+A*e) (velocity : e^2 ≤ 3*d*e+2*d*b) :
    e+b ≤ mixedFactor A*d := by
  have he' : e ≤ (5+6*A)*d := by
    rcases le_or_gt e d with h|h
    · exact h.trans (le_mul_of_one_le_left hd (by linarith))
    have hb : b ≤ (1+3*A)*e := by
      linarith only [pressure,mul_le_mul_of_nonneg_left h.le (by positivity : 0 ≤ 1+2*A)]
    apply le_of_mul_le_mul_right _ (hd.trans_lt h)
    linarith only [velocity,mul_le_mul_of_nonneg_left hb hd]
  unfold mixedFactor
  linarith only [he',pressure,mul_le_mul_of_nonneg_left he' hA]

private theorem div_estimate {y : W} (F : Forms X P M Q) (hy : y ∈ X.dir) (p : Q) :
    |⟪p,F.div y⟫| ≤ ‖p‖*(2*‖F.grad y‖) :=
  (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (F.trace _ hy) (norm_nonneg _))

variable (r : Mixed E z π w q) (stable : Stable E A) (hA : 0 ≤ A)
    {q₀ : Q} {y : W} (hq : q₀ ∈ E.pres) (hy : y ∈ E.vel)
include r hq

/-- Orthogonality tested against the error minus any conforming
approximation, with a freely chosen discrete pressure. -/
theorem Mixed.identity (hy : y ∈ E.vel) :
    ‖F.grad (z-ι w)‖^2=⟪F.grad (z-ι w),F.grad (z-y)⟫-⟪π-q,F.div (z-y)⟫+
      ⟪π-q₀,F.div (z-ι w)⟫ := by
  have h := r.orthogonal _ (E.vel.sub_mem hy (E.member w))
  rw [show y-ι w=z-ι w-(z-y) by abel,map_sub F.grad (z-ι w) (z-y),inner_sub_right,
    map_sub F.div,inner_sub_right,real_inner_self_eq_norm_sq,inner_sub_left,r.divergence r.pres] at h
  rw [inner_sub_left _ q₀,r.divergence hq]
  linarith only [h]

/-- Velocity estimate before absorbing the pressure error. -/
theorem Mixed.velocity (hy : y ∈ E.vel) :
    let d := ‖F.grad (z-y)‖+‖π-q₀‖
    ‖F.grad (z-ι w)‖^2 ≤ 3*d*‖F.grad (z-ι w)‖+2*d*‖π-q‖ := by
  intro d
  have h₁ := real_inner_le_norm (F.grad (z-ι w)) (F.grad (z-y))
  have h₂ := (abs_le.mp (div_estimate F (X.dir.sub_mem r.dir (E.dir hy)) (π-q))).1
  have h₃ := (le_abs_self _).trans (div_estimate F r.error_dir (π-q₀))
  rw [r.identity hq hy]
  unfold d
  linarith only [h₁,h₂,h₃,mul_nonneg (norm_nonneg (F.grad (z-y))) (norm_nonneg (F.grad (z-ι w))),
    mul_nonneg (norm_nonneg (π-q₀)) (norm_nonneg (F.grad (z-ι w))),
    mul_nonneg (norm_nonneg (π-q₀)) (norm_nonneg (π-q))]

include stable hA

/-- Inf-sup applied to the difference of two discrete pressures. -/
theorem Mixed.pressure_error :
    ‖π-q‖ ≤ (1+2*A)*‖π-q₀‖+A*‖F.grad (z-ι w)‖ := by
  obtain ⟨v,hv,hn,hb⟩ := stable _ (E.pres.sub_mem hq r.pres)
  have h₁ := (real_inner_le_norm (F.grad (z-ι w)) (F.grad v)).trans
    (mul_le_of_le_one_right (norm_nonneg _) hn)
  have h₂ := (abs_le.mp (div_estimate F (E.dir hv) (π-q₀))).1
  have h₃ : ⟪q₀-q,F.div v⟫ ≤ ‖F.grad (z-ι w)‖+2*‖π-q₀‖ := by
    rw [show q₀-q=π-q-(π-q₀) by abel,inner_sub_left,← r.orthogonal v hv]
    linarith only [h₁,h₂,mul_le_of_le_one_right (norm_nonneg (π-q₀)) hn]
  linarith only [norm_sub_le_norm_sub_add_norm_sub π q₀ q,hb,mul_le_mul_of_nonneg_left h₃ hA]

/-- Mixed Céa estimate from Galerkin orthogonality and inf-sup, for
every admissible choice of approximants. -/
theorem Mixed.quasi_optimal (hy : y ∈ E.vel) :
    ‖F.grad (z-ι w)‖+‖π-q‖ ≤ mixedFactor A*(‖F.grad (z-y)‖+‖π-q₀‖) := by
  apply absorb hA (by positivity) _ (r.velocity hq hy)
  exact (r.pressure_error stable hA hq).trans (by gcongr; exact le_add_of_nonneg_left (norm_nonneg _))

end CNSAV.FEM
