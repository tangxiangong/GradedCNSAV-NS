import CNSAV.SimplexDerivative
import CNSAV.NormalCoordinates

/-! The scalar divergence formula on a reference triangle, with all three edge terms. -/

namespace CNSAV.FEM
open Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology
variable {i j m n : ℕ} {x y a b : ℝ} {φ ψ : Plane → ℝ} {T : Triangle}
open Domain
variable {u v w : Plane} {f : Plane → Plane} {l : Fin 3}

/-- Reference-side integral with parameter in the unit interval. -/
noncomputable def sideValue (φ : Plane → ℝ) (j : Fin 3) :=
  ∫ t in (0:ℝ)..1, φ (refSide j t)

private theorem axial_boundary (hφ : ContDiff ℝ ∞ φ) (i : Fin 2) :
    (∫ z in interior reference, fderiv ℝ φ z (axis i))=
      (∫ t in (0:ℝ)..1, φ (slice i t (1-t)))-(∫ t in (0:ℝ)..1, φ (slice i t 0)) := by
  have h : Continuous (fun z => fderiv ℝ φ z (axis i)) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hs (p : ℝ → ℝ) (hp : Continuous p) : Continuous (fun t => φ (slice i t (p t))) := by
    apply hφ.continuous.comp
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
      (show Continuous (fun t => WithLp.ofLp (slice i t (p t))) from ?_)
    apply continuous_pi
    intro j
    fin_cases i <;> fin_cases j <;> simp [slice] <;> first | exact hp | exact continuous_id
  have h₁ := hs (fun t => 1-t) (continuous_const.sub continuous_id)
  have h₂ := hs (fun _ => 0) continuous_const
  rw [reference_slices h i,← intervalIntegral.integral_sub (h₁.intervalIntegrable _ _)
    (h₂.intervalIntegrable _ _),← open_integral _ zero_le_one]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  dsimp only
  rw [open_integral _ (sub_nonneg.mpr ht.2.le),slice_fundamental hφ]

/-- Reversing either of the two section parameterizations gives
the positive boundary orientation for the reference side integral. -/
theorem side_flip (φ : Plane → ℝ) (j : Fin 3) :
    (∫ t in (0:ℝ)..1, φ (refSide j (1-t)))=sideValue φ j := by
  simpa [sideValue] using intervalIntegral.integral_comp_sub_left
    (a := (0:ℝ)) (b := 1) (fun t => φ (refSide j t)) 1

/-- The two coordinate integrations use the same diagonal. -/
theorem simplex_boundary (hφ : ContDiff ℝ ∞ φ) (v : Plane) :
    (∫ z in interior reference, fderiv ℝ φ z v)=
      ∑ j, signedArea v ((side j).2-(side j).1)*sideValue φ j := by
  have h (i : Fin 2) : Continuous (fun z => fderiv ℝ φ z (axis i)) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hi (i) := ((h i).continuousOn.integrableOn_compact
    (μ := volume) compact_reference).mono_set interior_subset
  have h₀ : (∫ z in interior reference, fderiv ℝ φ z (axis 0))=
      sideValue φ 1-sideValue φ 2 := by
    rw [axial_boundary hφ,← side_flip φ 2]
    simp [sideValue,slice,(refSide_eq _).2.1,(refSide_eq _).2.2]
  have h₁ : (∫ z in interior reference, fderiv ℝ φ z (axis 1))=
      sideValue φ 1-sideValue φ 0 := by
    rw [axial_boundary hφ,← side_flip φ 1]
    simp [sideValue,slice,(refSide_eq _).1,(refSide_eq _).2.1]
  simp_rw [scalar_direction φ _ v]
  rw [integral_add ((hi _).const_mul _) ((hi _).const_mul _),
    integral_const_mul,integral_const_mul,h₀,h₁,Fin.sum_univ_three]
  simp [signedArea,side,axis]
  ring

end CNSAV.FEM
