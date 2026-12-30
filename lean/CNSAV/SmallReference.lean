import CNSAV.Window
import CNSAV.InitialEnergy

/-! Smallness of the Galerkin dissipation, the solution and its interval
mean. All small quantities are measured on the same time window. -/

namespace CNSAV.Paper
open scoped RealInnerProductSpace BigOperators
open DiscreteInitial

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {N n i j cut : ℕ} {t : ℕ → ℝ} {τ α K R C p γ a b ρ δ ε : ℝ}
    {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {Z : Seminorm ℝ V}
    {L D : V →ₗ[ℝ] V} {u₀ z : V} {u : ℝ → V} {U P : ℕ → V} {S : ℕ → ℝ}
open LocalLoad MeasureTheory Set

/-- Translation of the mean by a fixed vector. -/
theorem meanAt_sub_const (hu : Continuous u) (hi : t n < t (n+1)) (z : V) :
    meanAt t (fun s => u s-z) n = meanAt t u n-z := by
  rw [meanAt,intervalIntegral.integral_sub (hu.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,smul_sub,inv_smul_smul₀ (sub_pos.mpr hi).ne']
  rfl

variable {g : Grid N t τ α} (w : Window g γ K R p ε ρ C b)
    (hz : SmoothTest J B Z L u₀ z ρ C) (sp : VelocityEstimates J B Z K)
    (f : Flow J B u₀ u) (init : ‖u₀‖^2 ≤ R)
include hz sp

/-- Interpolation against a mass approximation for any positive
strong-norm budget and any bound on the weighted Stokes image. -/
theorem SmoothTest.weighted {x : V} {s A : ℝ} (hs : 0 ≤ s) (hρ : 0 < ρ)
    (h₁ : ρ ≤ 1) (hε : 0 < ε) (ht : max C (2*C^2)*s ≤ ρ^2)
    (href : (4*K*(|A|+1)+1)*ρ ≤ ε^2) (hx : ‖x-z‖ ≤ 2*ρ)
    (ha : s*‖stokesOperator J x‖ ≤ A) : Real.sqrt s*Z x ≤ ε := by
  have hK := zero_le_one.trans sp.one
  have hC := (norm_nonneg _).trans hz.image
  have h := InitialEnergy.weighted_comparison_from_interpolation
    (stokesOperator J).toLinearMap Z x z hs hK (apply_nonneg _ _)
    (by simpa only [sub_add_cancel] using map_add_le_add Z (x-z) z)
    (sp.agmon (x-z)) ha (hz.image.trans (le_max_left C (2*C^2)))
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (apply_nonneg _ _) hz.strong 2)
      (by norm_num : (0:ℝ) ≤ 2)).trans (le_max_right _ _))
  have hsmall := ht.trans (by nlinarith [h₁] : ρ^2 ≤ ρ)
  have hB := (mul_nonneg hs (norm_nonneg _)).trans ha
  have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2*K))
    (add_le_add (le_abs_self _) (hsmall.trans h₁)) (by positivity :
      0 ≤ A+max C (2*C^2)*s) (by positivity)
  have hm := (add_le_add hmul hsmall).trans (le_of_eq
    (show 2*K*(2*ρ)*(|A|+1)+ρ = (4*K*(|A|+1)+1)*ρ by ring))
  exact (sq_le_sq₀ (by positivity) hε.le).mp (h.trans (hm.trans href))

include f init

/-- Comparison of an arbitrary Galerkin flow with one smooth field.
The scale only restricts the integrated weak increment. -/
theorem SmoothTest.initial_energy {s : ℝ} (hs : 0 ≤ s)
    (ht : referenceCost K R C*Real.sqrt s ≤ ρ^2) :
    ‖u s-z‖^2+2*(∫ x in (0:ℝ)..s, ‖J.symm (u x)‖^2) ≤ 2*ρ^2 := by
  have h := sp.initial_increment f init hs
  have h₁ := (LocalLoad.pairing J (u s-u₀) z).trans
    (mul_le_mul h ((sp.grad _).trans hz.strong) (norm_nonneg _)
      ((show 0 ≤ negativeNorm J (u s-u₀) from norm_nonneg _).trans h))
  have h₂ : 2*⟪u₀-u s,z⟫ ≤ referenceCost K R C*Real.sqrt s := by
    rw [← neg_sub (u s) u₀,inner_neg_left]
    unfold referenceCost
    linarith only [(abs_le.mp h₁).1]
  apply (InitialEnergy.comparison_bound u₀ (u s) z (f.energy s) hz.approx h₂).trans
  linarith only [ht]

/-- The initial energy comparison controls the distance to the test. -/
theorem SmoothTest.initial_mass {s : ℝ} (hs : 0 ≤ s) (hρ : 0 < ρ)
    (ht : referenceCost K R C*Real.sqrt s ≤ ρ^2) : ‖u s-z‖ ≤ 2*ρ := by
  have hd := intervalIntegral.integral_nonneg (μ := volume) (f := fun x => ‖J.symm (u x)‖^2)
    hs (fun _ _ => sq_nonneg _)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) hρ.le)).mp
  linarith only [hz.initial_energy sp f init hs ht,hd,sq_nonneg ρ]

include w

omit f init in
/-- Strong smallness from a mass approximation and a bounded weighted
Stokes image. This works both at points and for averages. -/
theorem Window.strong {x : V} {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ b)
    (hx : ‖x-z‖ ≤ 2*ρ) (ha : s*‖stokesOperator J x‖ ≤ patchCap g K R) :
    Real.sqrt s*Z x ≤ ε :=
  hz.weighted sp hs w.pos w.one w.tolerance (w.bounds hs hs').2.2.2 w.ref hx ha

/-- The negative norm increment tested on the smooth comparison gives
uniform smallness of the mass distance and of the dissipation integral. -/
theorem Window.reference_energy {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ b) :
    ‖u s-z‖^2+2*(∫ x in (0:ℝ)..s, ‖J.symm (u x)‖^2) ≤ 2*ρ^2 :=
  hz.initial_energy sp f init hs (w.bounds hs hs').2.2.1

/-- The projected smooth velocity approximates all reference values
on the initial interval in mass. -/
theorem Window.mass {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ b) : ‖u s-z‖ ≤ 2*ρ :=
  hz.initial_mass sp f init hs w.pos (w.bounds hs hs').2.2.1

/-- Uniform smallness at positive reference times below the cutoff. -/
theorem Window.reference {s : ℝ} (hs : 0 < s) (hs' : s ≤ b) :
    Real.sqrt s*Z (u s) ≤ ε := by
  obtain ⟨_,h₁,h₂⟩ := f.patch_cap sp.products init g
  exact w.strong hz sp hs.le hs' (w.mass hz sp f init hs.le hs')
    ((sp.reference f init hs).1.image.trans (h₁.trans h₂))

/-- Smallness of the actual reference mean, with the weight evaluated
at the right endpoint. No finite-dimensional norm equivalence is used. -/
theorem Window.mean (zero : t 0=0) (inc : ∀ i < N+2, t i < t (i+1))
    (lo : 2 ≤ n) (hi : n < N+2) (ht : t (n+1) ≤ b) :
    Real.sqrt (t (n+1))*Z (meanAt t u n) ≤ ε := by
  obtain ⟨hl,hh,_⟩ := g.patch_geometry zero inc lo hi
  have hs := hl.trans hh
  apply w.strong hz sp (hs.trans (inc n hi)).le ht _
    (f.patch sp.products init g zero inc 2 lo hi).mean.image
  rw [← meanAt_sub_const f.cont (inc n hi)]
  exact meanAt_norm (inc n hi) (fun s h => w.mass hz sp f init
    (hs.le.trans h.1) (h.2.trans ht))

end CNSAV.Paper
