import CNSAV.CellMeasure
import CNSAV.PolynomialFields
import Mathlib.Topology.ContinuousMap.Compact

/-! Fixed-domain maps for the polynomial inverse inequalities. -/

namespace CNSAV.FEM
open Set MeasureTheory Filter Metric
open scoped ContDiff ENNReal Topology RealInnerProductSpace

variable {Ω : Polygon} {n k : ℕ} {h A : ℝ} {mesh : Triangulation Ω n h A}
    {T : Triangle} {ι : Type*} [Fintype ι]
    {p q : Plane → EuclideanSpace ℝ ι}

/-- The closure of the reference interior is compact without
having to choose a boundary representative of a mass field. -/
instance compact_refInterior : CompactSpace (closure (interior reference)) :=
  isCompact_iff_compactSpace.mp
    (compact_reference.of_isClosed_subset isClosed_closure
      (closure_minimal interior_subset compact_reference.isClosed))

/-- Value in the mass space of the open reference element. -/
noncomputable def refMass (ι : Type*) [Fintype ι] (k : ℕ) :
    polynomialFields ι k →ₗ[ℝ] Lp (EuclideanSpace ℝ ι) 2 (volume.restrict (interior reference)) where
  toFun z := (compact_mass compact_reference (PolyField.smooth z.prop).continuous).toLp _
  map_add' _ _ := MemLp.toLp_add _ _
  map_smul' a _ := MemLp.toLp_const_smul a _

/-- Restriction to the closed support of the open reference measure. -/
noncomputable def refValue (ι : Type*) [Fintype ι] (k : ℕ) :
    polynomialFields ι k →ₗ[ℝ] C(closure (interior reference),EuclideanSpace ℝ ι) where
  toFun z := ⟨fun x => z.val x.val,(PolyField.smooth z.prop).continuous.comp continuous_subtype_val⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Interior derivative measured in the operator norm and integrated
in the open reference element. -/
noncomputable def refDerivative (ι : Type*) [Fintype ι] (k : ℕ) :
    polynomialFields ι k →ₗ[ℝ] Lp (Plane →L[ℝ] EuclideanSpace ℝ ι) 2
      (volume.restrict (interior reference)) where
  toFun z := (compact_mass compact_reference
    ((PolyField.smooth z.prop).continuous_fderiv (by simp))).toLp _
  map_add' z w := by
    have hd (x : polynomialFields ι k) := (PolyField.smooth x.prop).differentiable (by simp)
    have h : fderiv ℝ (z+w).val=fderiv ℝ z.val+fderiv ℝ w.val :=
      funext fun t => fderiv_add (hd z t) (hd w t)
    simp only [h]
    exact MemLp.toLp_add _ _
  map_smul' a z := by
    have h : fderiv ℝ (a • z).val=a • fderiv ℝ z.val :=
      funext fun t => fderiv_const_smul ((PolyField.smooth z.prop).differentiable (by simp) t) a
    simp only [h]
    exact MemLp.toLp_const_smul a _

/-- A mass-zero polynomial vanishes pointwise in the reference
interior by continuity and positivity of area on open balls. -/
theorem refMass_zero {z : polynomialFields ι k} (h : refMass ι k z=0) :
    EqOn z.val 0 (interior reference) := by
  have ha : refMass ι k z =ᵐ[volume.restrict (interior reference)] z.val :=
    (compact_mass compact_reference (PolyField.smooth z.prop).continuous).coeFn_toLp
  rw [h] at ha
  exact Measure.eqOn_open_of_ae_eq (ha.symm.trans (Lp.coeFn_zero _ _ _))
    isOpen_interior (PolyField.smooth z.prop).continuous.continuousOn continuous_zero.continuousOn

end CNSAV.FEM
