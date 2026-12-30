import CNSAV.RTPhysicalResidual
import CNSAV.RTReferenceMass

/-! Mass and first weak derivative of the inverse Piola transformation, with both shape factors. -/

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

/-- Changing the vector frame costs at most its squared operator norm on the cell mass. -/
theorem transformed_field (T : Triangle) (hf : Continuous f) (L : Plane →L[ℝ] Plane) :
    (∫ x in interior T.cell, ‖L (f x)‖^2) ≤ ‖L‖^2*(∫ x in interior T.cell, ‖f x‖^2) := by
  rw [← integral_const_mul]
  have hi (u : Plane → Plane) (h : Continuous u) :=
    mass_integrable (compact_mass T.compact h)
  apply integral_mono (hi _ (L.continuous.comp hf)) ((hi _ hf).const_mul _)
  intro x
  change ‖L (f x)‖^2 ≤ ‖L‖^2*‖f x‖^2
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm _) _

/-- The inverse-frame contribution is common to the mass and derivative,
and differentiation of the argument contributes the physical scale. -/
theorem piola_mass (ht : T.Shape h κ) (hf : Continuous f)
    (hp : StronglyMeasurable P) (hm : MemLp P 2 (volume.restrict (interior T.cell)))
    (hw : WeakDerivative (interior T.cell) f P) :
    ∃ (F : Whole Plane) (G : Whole (Plane →L[ℝ] Plane)),
      F =ᵐ[area simplex] pulled T f ∧ WeakDerivative simplex.region F G ∧
      T.jac*(‖F‖^2+‖G‖^2) ≤ (κ/h)^2*((∫ x in interior T.cell, ‖f x‖^2)+
        (κ*h)^2*(∫ x in interior T.cell, ‖P x‖^2)) := by
  let L := T.frame.symm.toContinuousLinearMap
  obtain ⟨hs,hi,hh⟩ := transformed_mass L hp hm
  obtain ⟨F,G,hF,hG,he,hd⟩ := reference_witnesses ht (L.continuous.comp hf)
    hs hi (range_map hf hm hw L)
  refine ⟨F,G,hF,hG,?_⟩
  have hb : ‖L‖^2 ≤ (κ/h)^2 := pow_le_pow_left₀ (norm_nonneg _) ht.inverse_frame _
  rw [mul_add,he,mul_add,mul_left_comm ((κ/h)^2) ((κ*h)^2)]
  exact add_le_add ((transformed_field T hf L).trans (mul_le_mul_of_nonneg_right hb
    (integral_nonneg fun _ => sq_nonneg _))) (hd.trans (mul_le_mul_of_nonneg_left
    (hh.trans (mul_le_mul_of_nonneg_right hb (integral_nonneg fun _ => sq_nonneg _)))
    (sq_nonneg _)))

end Raviart

end CNSAV.Domain
