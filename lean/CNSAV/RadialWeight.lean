import CNSAV.StripEnergy
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! Local integrability of the residual radial weight by mathlib's Haar integration theorem. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Whole E} {G : Whole (Plane →L[ℝ] E)}
    {f : Plane → E} {g : Plane → Plane →L[ℝ] E}
    {B : Radii Ω} {x y z : Plane} {r s R M : ℝ}
namespace Increment
variable {φ : Plane → ℝ}

/-- The residual singularity after bounding a first difference by
its length. It is used only up to the diameter of the domain. -/
noncomputable def radial (Ω : Polygon) (r : ℝ) (z : Plane) :=
  (Iic (diam Ω.region)).indicator (fun t : ℝ => t^(-(2*r))) ‖z‖

/-- The radial weight is nonnegative, including its assigned value at zero. -/
theorem radial_nonneg (Ω : Polygon) (r : ℝ) (z : Plane) : 0 ≤ radial Ω r z := by
  by_cases h : ‖z‖ ≤ diam Ω.region
  · rw [radial,indicator_of_mem (mem_Iic.mpr h)]
    positivity
  · rw [radial,indicator_of_notMem (mt mem_Iic.mp h)]

/-- In dimension two the radial integral reduces to the continuous
power 1-2r on a compact interval when r is subcritical. -/
theorem radial_integrable (Ω : Polygon) (hr : r < 1/2) : Integrable (radial Ω r) := by
  let D := diam Ω.region
  let g := (Iic D).indicator (fun t : ℝ => t^(-(2*r)))
  have hc : Continuous (fun t : ℝ => t^(1-2*r)) :=
    continuous_id.rpow_const (fun _ => Or.inr (by linarith))
  have hi : IntegrableOn (fun t : ℝ => t^(1-2*r)) (Ioc 0 D) :=
    hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  apply (integrable_fun_norm_addHaar (volume : Measure Plane) (f := g)).mpr
  have h := hi.integrable_indicator measurableSet_Ioc
  refine h.integrableOn.congr_fun_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simp only [Plane,finrank_euclideanSpace_fin,show (2:ℕ)-1=1 by decide,pow_one,smul_eq_mul]
  by_cases hd : t ≤ D
  · rw [indicator_of_mem (show t ∈ Ioc 0 D from ⟨ht,hd⟩)]
    unfold g
    rw [indicator_of_mem (mem_Iic.mpr hd),sub_eq_add_neg,Real.rpow_add (mem_Ioi.mp ht),
      Real.rpow_one]
  · simp [g,hd]

end Increment

end CNSAV.Domain
