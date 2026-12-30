import CNSAV.RTSmoothBound
import CNSAV.RTObservationLimit

/-! Uniform control of the six normal data by the mass and weak first derivative. -/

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

/-- A reference representative has no more mass than any of its
extensions to the full plane. -/
theorem restrict_square (he : F =ᵐ[area simplex] f) :
    (∫ x in interior reference, ‖f x‖^2) ≤ ‖F‖^2 := by
  have hi := mass_integrable (Lp.memLp F)
  have h : (fun x => ‖f x‖^2) =ᵐ[area simplex] fun x => ‖F x‖^2 :=
    he.mono fun _ h => by simp only [h]
  change (∫ x, ‖f x‖^2 ∂area simplex) ≤ _
  rw [integral_congr_ae h]
  refine (integral_mono_measure Measure.restrict_le_self
    (Eventually.of_forall fun _ => sq_nonneg _) hi).trans ?_
  rw [← l2_square (Lp.memLp F),Lp.toLp_coeFn]

/-- First-order weak control of one fitted boundary value.
The regularized gradients need only be bounded in mass. -/
theorem observation (j : Fin 3) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Plane → Plane) (F : Whole Plane) (G : Whole (Plane →L[ℝ] Plane)),
      Continuous f → F =ᵐ[area simplex] f → WeakDerivative simplex.region F G →
      ‖fit (trace f j) s‖^2 ≤ C*(‖F‖^2+‖G‖^2) := by
  obtain ⟨B⟩ := simplex.radii
  obtain ⟨C,hC,h⟩ := smooth_observation j s
  refine ⟨C,hC,?_⟩
  intro f F G hf he hw
  have ht := observation_limit B hf he j s
  have hv := InteriorZoom.samples_limit B.center B.pos F
  apply le_of_tendsto_of_tendsto' (ht.norm.pow 2)
    (((hv.norm.pow 2).add_const (‖G‖^2)).const_mul C)
  intro n
  refine (h _ (InteriorZoom.regular B.center B.pos n F)).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add
    (restrict_square (ae_restrict_of_ae (InteriorZoom.samples_ae B.center B.pos n F)))
    (InteriorZoom.gradient_mass B hw n).2) hC

/-- All six observations share a constant independent of the affine frame. -/
theorem edge_data_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Plane → Plane) (F : Whole Plane) (G : Whole (Plane →L[ℝ] Plane)),
      Continuous f → F =ᵐ[area simplex] f → WeakDerivative simplex.region F G →
      ‖data f‖^2 ≤ C*(‖F‖^2+‖G‖^2) := by
  choose c₀ h₀ b₀ using fun j => observation j 0
  choose c₁ h₁ b₁ using fun j => observation j 1
  let C := ∑ i, (c₀ i+c₁ i)
  have hn (i) : 0 ≤ c₀ i+c₁ i := add_nonneg (h₀ i) (h₁ i)
  have hc : 0 ≤ C := Finset.sum_nonneg fun i _ => hn i
  refine ⟨C,hc,?_⟩
  intro f F G hf he hw
  let D := ‖F‖^2+‖G‖^2
  have hd : 0 ≤ D := by unfold D; positivity
  have hm : 0 ≤ C*D := mul_nonneg hc hd
  rw [← Real.sq_sqrt hm,sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),
    pi_norm_le_iff_of_nonempty]
  intro i
  have hi : c₀ i+c₁ i ≤ C :=
    Finset.single_le_sum (f := fun i => c₀ i+c₁ i) (fun i _ => hn i) (Finset.mem_univ i)
  rw [Prod.norm_def,max_le_iff]
  refine ⟨Real.le_sqrt_of_sq_le ?_,Real.le_sqrt_of_sq_le ?_⟩
  · exact (b₀ i f F G hf he hw).trans
      (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right (h₁ i)).trans hi) hd)
  · exact (b₁ i f F G hf he hw).trans
      (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left (h₀ i)).trans hi) hd)

end Raviart

end CNSAV.Domain
