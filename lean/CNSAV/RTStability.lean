import CNSAV.RTObservation

/-! A single reference L² error bound from the eight degrees of freedom. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace Raviart
variable {x y z v w : Plane} {f g : Plane → Plane} {T : Triangle}
    {i j : Fin 3} {s t a b c M : ℝ} {φ ψ : Plane → ℝ}
    {n : ℕ} {h A κ : ℝ} {mesh : Triangulation Ω n h A}
variable {d e : Fin 3 → ℝ × ℝ} {L : Plane →L[ℝ] Plane}
variable {F : Whole Plane} {G : Whole (Plane →L[ℝ] Plane)} {B : Radii simplex}
    {P Q : Plane → Plane →L[ℝ] Plane}

/-- The assembled reference polynomial has a uniform bound in the two
input masses, including the observations of the continuous trace. -/
theorem project_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Plane → Plane) (F : Whole Plane) (G : Whole (Plane →L[ℝ] Plane)),
      Continuous f → F =ᵐ[area simplex] f → WeakDerivative simplex.region F G →
      (∫ x in interior reference, ‖project f x‖^2) ≤ C*(‖F‖^2+‖G‖^2) := by
  obtain ⟨C,hC,h⟩ := edge_data_bound
  let A := (area simplex).real univ
  have ha : 0 ≤ A := (area_positive _).le
  refine ⟨‖assemble‖^2*(C+A),by positivity,?_⟩
  intro f F G hf he hw
  let D := ‖F‖^2+‖G‖^2
  have hd : 0 ≤ D := by unfold D; positivity
  refine (reference_mass f).trans ?_
  rw [mul_pow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have h₁ : ‖data f‖^2 ≤ (C+A)*D :=
    (h f F G hf he hw).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right ha) hd)
  have h₂ : ‖∫ x in interior reference, f x‖^2 ≤ (C+A)*D :=
    (vector_moments hf).trans (mul_le_mul (le_add_of_nonneg_left hC)
      ((restrict_square he).trans (le_add_of_nonneg_right (sq_nonneg _)))
      (integral_nonneg fun _ => sq_nonneg _) (by positivity))
  rw [Prod.norm_def,max_def]
  split
  · exact h₂
  · exact h₁

/-- Estimate the difference itself, on the reference triangle, with a constant
selected before the input, mesh and affine change of variables. -/
theorem stability :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Plane → Plane) (F : Whole Plane) (G : Whole (Plane →L[ℝ] Plane)),
      Continuous f → F =ᵐ[area simplex] f → WeakDerivative simplex.region F G →
      (∫ x in interior reference, ‖f x-project f x‖^2) ≤ C*(‖F‖^2+‖G‖^2) := by
  obtain ⟨C,hC,h⟩ := project_bound
  refine ⟨2*(1+C),by positivity,?_⟩
  intro f F G hf he hw
  have hp := (smooth f).continuous
  have hi := on_reference (hf.norm.pow 2)
  have hj := on_reference (hp.norm.pow 2)
  have hk : IntegrableOn (fun x => ‖f x‖^2+‖project f x‖^2) (interior reference) := hi.add hj
  refine (integral_mono (on_reference ((hf.sub hp).norm.pow 2)) (hk.const_mul 2) ?_).trans ?_
  · intro x
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
    nlinarith only [sq_nonneg (‖f x‖-‖project f x‖)]
  · rw [integral_const_mul,integral_add hi hj,mul_assoc,one_add_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add
      ((restrict_square he).trans (le_add_of_nonneg_right (sq_nonneg _))) (h f F G hf he hw))
      zero_le_two

end Raviart

end CNSAV.Domain
