import CNSAV.ConjugateTest
import CNSAV.WeightedMean
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Uniform conjugate-pair estimate on smooth restrictions by the distance-weighted Caccioppoli and Poincaré inequalities. -/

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

/-- Pass from compact tests to the full boundary weight by dominated
convergence, without assuming any boundary value of either scalar. -/
theorem SmoothPair.caccioppoli (hp : SmoothPair Ω φ ψ) (B : Radii Ω) :
    (∫ x, energy B φ x ∂area Ω) ≤ 4*∫ x, ψ x^2 ∂area Ω := by
  let f := fun n x => cutoff B n x^2*‖nabla φ x‖^2
  have ht (n : ℕ) : Test Ω (cutoff B n) :=
    smooth_test B (scaled_density (radiusSeq_pos n)) (radiusSeq_pos n)
  have hf (n : ℕ) : Continuous (f n) :=
    ((ht n).smooth.continuous.pow _).mul ((nabla_smooth hp.left).continuous.norm.pow _)
  have h : Tendsto (fun n => ∫ x, f n x ∂area Ω) atTop (𝓝 (∫ x, energy B φ x ∂area Ω)) := by
    apply tendsto_integral_of_dominated_convergence (energy B φ)
      (fun n => (hf n).aestronglyMeasurable) (area_integrable Ω (energy_cont B hp.left))
    · intro n
      filter_upwards with x
      have he := bounds B (scaled_density (radiusSeq_pos n)) (radiusSeq_pos n) x
      rw [Real.norm_of_nonneg (by unfold f; positivity)]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ ((le_max_right _ _).trans he.1) he.2 _) (sq_nonneg _)
    · filter_upwards with x
      exact ((cutoff_limit B x).pow 2).mul tendsto_const_nhds
  exact le_of_tendsto' h fun n => hp.cutoff_energy (ht n)
    (smooth_gradient B (scaled_density (radiusSeq_pos n)))

/-- Squared constant depending only on the polygon used for both fields. -/
noncomputable def coefficient (B : Radii Ω) := 3488*(diam Ω.region)^2/B.a^2

/-- The conjugacy constant is nonnegative. -/
theorem coefficient_nonneg (B : Radii Ω) : 0 ≤ coefficient B := by
  unfold coefficient
  positivity

/-- The oscillation of the first scalar is bounded by the mass of its
conjugate. All constants precede the choice of the smooth pair. -/
theorem SmoothPair.oscillation (hp : SmoothPair Ω φ ψ) (B : Radii Ω) :
    (∫ y, ∫ x, (φ x-φ y)^2 ∂area Ω ∂area Ω) ≤
      2*(area Ω).real univ*(coefficient B*(∫ x, ψ x^2 ∂area Ω)) := by
  obtain ⟨m,hm⟩ := weighted_poincare B hp.left
  have ha := B.pos
  apply (centered_upper Ω hp.left.continuous m).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg zero_le_two measureReal_nonneg)
  rw [coefficient,div_mul_eq_mul_div,le_div_iff₀' (by positivity)]
  exact (hm.trans (mul_le_mul_of_nonneg_left (hp.caccioppoli B) (by positivity))).trans_eq
    (by ring)

end Conjugacy

end CNSAV.Domain
