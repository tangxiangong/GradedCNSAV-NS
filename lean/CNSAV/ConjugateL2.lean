import CNSAV.ConjugateZoom
import CNSAV.ConjugateEnergy

/-! Friedrichs' inequality for conjugate square-integrable fields on every polygon of the paper. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {x y z c : Plane} {φ : Plane → ℝ} {f : Plane → Plane}
    {s t a C : ℝ} {p q : Scalar Ω} {u v : Velocity Ω} {B : Radii Ω}
variable {w z₀ : Scalar Ω} {i j : Fin 2} {ψ : Plane → ℝ}
    {R M D L K t₀ b d r : ℝ} {X Y : Whole ℝ} {S : Set Plane}
namespace Conjugacy
variable {θ : Plane → ℝ}
open InteriorZoom

/-- Estimate for the variance at a regularized scale, using exactly the
mass-space normalization of the physical pressure. -/
theorem Pair.scale (hp : Pair p q) (B : Radii Ω) (n : ℕ) :
    2*(area Ω).real univ*‖approx B n p‖^2-2*⟪constantOne Ω,approx B n p⟫^2 ≤
      2*(area Ω).real univ*(coefficient B*‖approx B n q‖^2) := by
  have h := (hp.regularized B n).oscillation B
  rw [← mass_variance (approx_ae B n p),mass_square_ae (approx_ae B n q)]
  simpa only [Real.norm_eq_abs,sq_abs] using h

/-- Passing to the mass limit needs no boundary regularity of the two
fields. The first component alone is normalized. -/
theorem friedrichs (B : Radii Ω) : Estimate Ω (Real.sqrt (coefficient B)) := by
  intro p q hp hm
  have ht := approx_limit B p
  have hu := approx_limit B q
  have hv := (tendsto_const_nhds (x := constantOne Ω)).inner (𝕜 := ℝ) ht
  have h := le_of_tendsto_of_tendsto'
    (((ht.norm.pow 2).const_mul (2*(area Ω).real univ)).sub ((hv.pow 2).const_mul 2))
    (((hu.norm.pow 2).const_mul (coefficient B)).const_mul (2*(area Ω).real univ))
    (hp.scale B)
  rw [integral_one,meanZero_iff.mp hm] at h
  norm_num only [zero_pow,mul_zero,sub_zero] at h
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (coefficient_nonneg B)]
  exact le_of_mul_le_mul_left h (mul_pos zero_lt_two (area_positive Ω))

end Conjugacy

end CNSAV.Domain
