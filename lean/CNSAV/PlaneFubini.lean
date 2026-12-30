import CNSAV.ReferenceGeometry
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Fubini in Euclidean coordinates, with either axis chosen for integration first. -/

namespace CNSAV.FEM
open Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology
variable {i j m n : ℕ} {x y a b : ℝ} {φ ψ : Plane → ℝ} {T : Triangle}

/-- Cartesian parametrization of a line parallel to an axis. The
last argument varies along axis zero or one as indicated by `i`. -/
noncomputable def slice (i : Fin 2) (x y : ℝ) : Plane :=
  if i=0 then !₂[y,x] else !₂[x,y]

/-- Cartesian Fubini on the actual Euclidean plane. -/
theorem plane_fubini (hφ : Integrable φ) (i : Fin 2) :
    (∫ z, φ z)=∫ x, ∫ y, φ (slice i x y) := by
  let e : Plane ≃ᵐ ℝ × ℝ :=
    (EuclideanSpace.measurableEquiv (Fin 2)).trans MeasurableEquiv.finTwoArrow
  have h : MeasurePreserving e := (volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_measurableEquiv (Fin 2))
  have hi : Integrable (φ ∘ e.symm) (volume.prod volume) :=
    ((h.symm e).integrable_comp hφ.aestronglyMeasurable).mpr hφ
  have he (x y : ℝ) : e.symm (x,y)= !₂[x,y] := by
    ext i
    fin_cases i <;> rfl
  rw [← (h.symm e).integral_comp e.symm.measurableEmbedding]
  change (∫ z, (φ ∘ e.symm) z ∂volume.prod volume)=_
  fin_cases i
  · rw [integral_prod_symm _ hi]
    simp [slice,he]
  · rw [integral_prod _ hi]
    simp [slice,he]

/-- Integration over a set described by open Cartesian sections.
No integrability of a discontinuous boundary extension is assumed. -/
theorem slice_integral {U : Set Plane} (i : Fin 2) (a b : ℝ) (l u : ℝ → ℝ)
    (hu : MeasurableSet U) (hφ : IntegrableOn φ U)
    (he : ∀ x y, slice i x y ∈ U ↔ x ∈ Ioo a b ∧ y ∈ Ioo (l x) (u x)) :
    (∫ z in U, φ z)=∫ x in Ioo a b, ∫ y in Ioo (l x) (u x), φ (slice i x y) := by
  rw [← integral_indicator hu,plane_fubini ((integrable_indicator_iff hu).mpr hφ) i,
    ← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Ioo a b
  · rw [indicator_of_mem hx,← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    filter_upwards with y
    simp only [indicator,he,hx,true_and]
  · simp [indicator,he,hx]

/-- Both orders of integration have the same variable upper endpoint
on the open unit triangle. -/
theorem reference_slices (hφ : Continuous φ) (i : Fin 2) :
    (∫ z in interior reference, φ z)=
      ∫ x in Ioo (0:ℝ) 1, ∫ y in Ioo (0:ℝ) (1-x), φ (slice i x y) := by
  apply slice_integral i _ _ (fun _ => 0) (fun x => 1-x) isOpen_interior.measurableSet
    ((hφ.continuousOn.integrableOn_compact compact_reference).mono_set interior_subset)
  intro x y
  fin_cases i <;> simp [slice,reference_open] <;> constructor <;>
    rintro ⟨h₁,h₂,h₃⟩ <;> first | exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩ |
      exact ⟨by linarith,by linarith,by linarith⟩

end CNSAV.FEM
