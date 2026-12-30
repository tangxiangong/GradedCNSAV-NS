import CNSAV.PairMajorant

/-! Control of the intrinsic fractional integral on a convex polygon by the weak derivative alone. -/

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
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
open BoundaryStrip

/-- Change variables from an ordered pair to starting point and
displacement. The outside integral is bounded by the finite radial
weight times the interior derivative energy. -/
theorem intrinsic (a : LocalH1 Ω.region f g) (hr : r ∈ Ioo (0:ℝ) (1/2)) :
    Integrable (differences r f) ((area Ω).prod (area Ω)) ∧
      interiorEnergy Ω r f ≤ (∫ z, radial Ω r z)*massSq g := by
  have hi := (radial_integrable Ω hr.2).mul_const (massSq g)
  obtain ⟨hj,hb⟩ := pair_majorant (Ω := Ω) (r := r) a.measurable hi (pair_bound a hr.1)
  rw [integral_mul_const] at hb
  exact ⟨hj,hb⟩

end Increment

end CNSAV.Domain
