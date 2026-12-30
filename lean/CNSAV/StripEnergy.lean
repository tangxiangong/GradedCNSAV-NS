import CNSAV.StripKernel

/-! The interior energy decomposes into disjoint annuli, with no summation loss. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace BoundaryStrip
variable {B : Radii Ω} {r t d s K : ℝ} {N i j : ℕ}
    {x y z : Plane}
variable {g : Plane → ℝ} {E : Type*} [NormedAddCommGroup E]
    {f : Plane → E} {R : ℝ}

/-- Squared mass in the boundary strip. -/
noncomputable def mass (B : Radii Ω) (t : ℝ) (f : Plane → E) :=
  ∫ x in strip B t, ‖f x‖^2

/-- Contribution of a single annulus to the interior fractional integral. -/
noncomputable def shell (B : Radii Ω) (K d r : ℝ) (f : Plane → E) :=
  ∫ p in annulus B K d, differences r f p ∂(area Ω).prod (area Ω)

/-- Sum of all interior contributions including the low-frequency range. -/
noncomputable def interiorEnergy (Ω : Polygon) (r : ℝ) (f : Plane → E) :=
  ∫ p, differences r f p ∂(area Ω).prod (area Ω)

/-- Positivity of the shell mass. -/
theorem mass_nonneg (B : Radii Ω) (t : ℝ) (f : Plane → E) : 0 ≤ mass B t f :=
  integral_nonneg fun _ => sq_nonneg _

/-- Nonnegativity of the fractional density at every pair. -/
theorem nonneg (r : ℝ) (f : Plane → E) (p : Plane × Plane) : 0 ≤ differences r f p := by
  unfold differences
  positivity

/-- The mass on any thin strip is bounded by the full mass. -/
theorem mass_bound (B : Radii Ω) (t : ℝ) (hf : Integrable (fun x => ‖f x‖^2)) :
    mass B t f ≤ massSq f :=
  integral_mono_measure Measure.restrict_le_self (Eventually.of_forall fun _ => sq_nonneg _) hf

/-- On a measurable strip the integral of the pointwise slice
cannot exceed the shell energy. -/
theorem slice_bound (B : Radii Ω) (t : ℝ)
    (hi : Integrable (layer B K d r f) ((area Ω).prod (area Ω))) :
    IntegrableOn (slice B K d r f) (strip B t) ∧
      (∫ x in strip B t, slice B K d r f x) ≤ shell B K d r f := by
  have hm : volume.restrict (strip B t) ≤ area Ω := Measure.restrict_mono
    (show strip B t ⊆ Ω.region from inter_subset_left) le_rfl
  have h : Integrable (slice B K d r f) (area Ω) := hi.integral_prod_left
  refine ⟨h.mono_measure hm,(integral_mono_measure hm
    (Eventually.of_forall fun _ => integral_nonneg fun _ => layer_nonneg _ _ _ _ _ _) h).trans_eq ?_⟩
  unfold shell
  rw [← integral_prod _ hi]
  exact integral_indicator (annulus_measurable _ _ _)

end BoundaryStrip

end CNSAV.Domain
