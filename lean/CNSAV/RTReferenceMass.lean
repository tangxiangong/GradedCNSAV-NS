import CNSAV.RTWeakCalculus
import CNSAV.RTStability

/-! Reference mass witnesses for the inverse frame of a physical weak derivative. -/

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

/-- Pull a continuous representative and its weak derivative onto the reference cell.
Both whole-space witnesses are cut off on that cell, with no derivative claimed on the boundary. -/
theorem reference_witnesses (ht : T.Shape h κ) (hf : Continuous f)
    (hp : StronglyMeasurable P) (hm : MemLp P 2 (volume.restrict (interior T.cell)))
    (hw : WeakDerivative (interior T.cell) f P) :
    ∃ (F : Whole Plane) (G : Whole (Plane →L[ℝ] Plane)),
      F =ᵐ[area simplex] f ∘ T.map ∧ WeakDerivative simplex.region F G ∧
      T.jac*‖F‖^2=(∫ x in interior T.cell, ‖f x‖^2) ∧
      T.jac*‖G‖^2 ≤ (κ*h)^2*(∫ x in interior T.cell, ‖P x‖^2) := by
  have a := cut_piece hf.measurable hp (mass_integrable (compact_mass T.compact hf))
    (mass_integrable hm) hw
  let U := (interior T.cell).indicator f
  let V := (interior T.cell).indicator P
  have hu : MemLp (U ∘ T.map) 2 volume :=
    (memLp_two_iff_integrable_sq_norm a.pulled.measurable.aestronglyMeasurable).mpr a.pulled.mass
  have hv : MemLp (pullGradient T V) 2 volume :=
    (memLp_two_iff_integrable_sq_norm a.pulled.derivative).mpr a.pulled.energy
  refine ⟨hu.toLp _,hv.toLp _,?_,a.pulled.weak.congr
    (ae_restrict_of_ae hu.coeFn_toLp.symm) (ae_restrict_of_ae hv.coeFn_toLp.symm),?_,?_⟩
  · refine EventuallyEq.trans (ae_restrict_of_ae hu.coeFn_toLp) ?_
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with x hx
    exact indicator_of_mem ((T.map_inside x).mpr hx) _
  · rw [l2_square hu,← cut_mass T f,T.mass]
    rfl
  · rw [l2_square hv,← cut_mass T P]
    exact a.derivative ht

/-- A constant change of vector frame costs one squared operator norm on each term. -/
theorem transformed_mass (L : Plane →L[ℝ] Plane)
    (hp : StronglyMeasurable P) (hm : MemLp P 2 (volume.restrict (interior T.cell))) :
    StronglyMeasurable (fun x => L.comp (P x)) ∧
    MemLp (fun x => L.comp (P x)) 2 (volume.restrict (interior T.cell)) ∧
    (∫ x in interior T.cell, ‖L.comp (P x)‖^2) ≤
      ‖L‖^2*(∫ x in interior T.cell, ‖P x‖^2) := by
  have hc : Continuous (fun q : Plane →L[ℝ] Plane => L.comp q) :=
    continuous_const.clm_comp continuous_id
  have hs := hc.comp_stronglyMeasurable hp
  have he (x) : ‖L.comp (P x)‖^2 ≤ ‖L‖^2*‖P x‖^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.opNorm_comp_le _ _) _
  have hi := (mass_integrable hm).const_mul (‖L‖^2)
  have hj : IntegrableOn (fun x => ‖L.comp (P x)‖^2) (interior T.cell) := by
    apply hi.mono' (hs.norm.pow 2).aestronglyMeasurable
    filter_upwards with x
    change ‖‖L.comp (P x)‖^2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact he x
  refine ⟨hs,(memLp_two_iff_integrable_sq_norm hs.aestronglyMeasurable).mpr hj,?_⟩
  rw [← integral_const_mul]
  exact integral_mono hj hi he

end Raviart

end CNSAV.Domain
