import CNSAV.InteriorFractional
import CNSAV.StripExtension
import CNSAV.ReferenceGeometry

/-! The two reference-element extension estimates derived on the actual unit simplex. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Whole E} {G : Whole (Plane →L[ℝ] E)}
    {f : Plane → E} {g : Plane → Plane →L[ℝ] E}
    {B : Radii Ω} {x y z : Plane} {r s R M : ℝ}
open BoundaryStrip Increment

/-- The open unit triangle as a convex polygon, with the three
vertices of the fixed affine reference map. -/
noncomputable def simplex : Polygon := by
  classical
  have h : (interior reference).Nonempty := by
    refine ⟨!₂[1/4,1/4],(reference_open _).mpr ?_⟩
    norm_num
  have ht : Convex ℝ reference := convex_convexHull _ _
  have hv : vertices.Finite := by simp [vertices]
  refine ⟨interior reference,isOpen_interior,h,
    compact_reference.isBounded.subset interior_subset,ht.interior,hv.toFinset,?_⟩
  rw [hv.coe_toFinset,ht.closure_interior_eq_closure_of_nonempty_interior h,
    compact_reference.isClosed.closure_eq]
  rfl

/-- An arbitrary mass field with square-integrable weak derivative
on the reference triangle has a subcritical zero extension. The
operator norm in LocalH1 is retained, for both vectors and tensors. -/
theorem reference_extension (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (hr : r ∈ Ioo (0:ℝ) (1/2)) : ∃ C, ReferenceExtension E r C := by
  obtain ⟨C,hc,h⟩ := BoundaryStrip.extension (E := E) simplex hr
  let D := ∫ z, Increment.radial simplex r z
  have hd : 0 ≤ D := integral_nonneg (radial_nonneg _ _)
  refine ⟨C*(1+D),?_⟩
  intro _ f g a
  obtain ⟨hj,hk⟩ := intrinsic (Ω := simplex) a hr
  obtain ⟨hu,he⟩ := h f a.measurable a.field a.mass hj
  refine ⟨hu,he.trans ?_⟩
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hc)
  change interiorEnergy simplex r f ≤ D*massSq g at hk
  linarith only [hk,massSq_nonneg g,mul_nonneg hd (massSq_nonneg f)]

end CNSAV.Domain
