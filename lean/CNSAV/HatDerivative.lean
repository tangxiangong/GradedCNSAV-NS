import CNSAV.HatProduct

/-! Weak directional derivatives of the compactly supported parameter stream. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
variable {i j k m n : ℕ} {x y z : Plane} {r s t a b c : ℝ} {φ ψ : Plane → ℝ}
    {T : Triangle} {Ω : Polygon}
variable {d : ℝ} {p q : ℝ → ℝ}

/-- Each weighted component of the weak gradient is integrable. -/
theorem row_integrable (hp : Continuous ψ) (i : Fin 2) :
    IntegrableOn (fun z => ψ z*hatRow i z) (interior unitSquare) := by
  letI : IsFiniteMeasure (volume.restrict (interior unitSquare)) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (measure_mono interior_subset).trans_lt square_compact.measure_lt_top⟩
  exact (row_mem square_compact continuous_id hp i).integrable (by norm_num)

/-- A smooth test times either weak coordinate derivative may be
integrated by parts on the square without boundary terms. -/
theorem hat_parts (hp : ContDiff ℝ ∞ ψ) (i : Fin 2) :
    (∫ z in interior unitSquare, ψ z*hatRow i z)=
      -(∫ z in interior unitSquare, fderiv ℝ ψ z (axis i)*hat z) := by
  have h : Continuous (fun z => fderiv ℝ ψ z (axis i)) :=
    (hp.continuous_fderiv (by simp)).clm_apply continuous_const
  rw [square_slices (row_integrable hp.continuous i) i,
    square_slices (((h.mul hat_continuous).continuousOn.integrableOn_compact
      square_compact).mono_set interior_subset) i,← integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  have hc : Continuous (slice i x) :=
    continuous_iff_continuousAt.mpr (fun t => (slice_derivative i x t).continuousAt)
  have hd (t) : HasDerivAt (ψ ∘ slice i x) (fderiv ℝ ψ (slice i x t) (axis i)) t :=
    (hp.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (slice_derivative i x t)
  have hi := (knots i).parts (h.comp hc) hd
  simp only [Function.comp_apply] at hi
  simp_rw [(hat_slice i x _).1,(hat_slice i x _).2,← mul_assoc]
  rw [integral_mul_const,hi,neg_mul,integral_mul_const]

/-- Directional action of the parameter gradient. -/
noncomputable def hatAlong (z w : Plane) := w 0*hatRow 0 z+w 1*hatRow 1 z

/-- The weak identity for an arbitrary direction, in particular a
column of the inverse of the physical matrix. -/
theorem hat_direction (hp : ContDiff ℝ ∞ ψ) (w : Plane) :
    (∫ z in interior unitSquare, ψ z*hatAlong z w)=
      -(∫ z in interior unitSquare, fderiv ℝ ψ z w*hat z) := by
  have hi (i : Fin 2) : IntegrableOn (fun z => fderiv ℝ ψ z (axis i)*hat z)
      (interior unitSquare) :=
    (((((hp.continuous_fderiv (by simp)).clm_apply continuous_const).mul
      hat_continuous)).continuousOn.integrableOn_compact square_compact).mono_set interior_subset
  have h₁ (z) : ψ z*hatAlong z w=w 0*(ψ z*hatRow 0 z)+w 1*(ψ z*hatRow 1 z) := by
    unfold hatAlong; ring
  have h₂ (z) : fderiv ℝ ψ z w*hat z=w 0*(fderiv ℝ ψ z (axis 0)*hat z)+
      w 1*(fderiv ℝ ψ z (axis 1)*hat z) := by rw [scalar_direction]; ring
  simp_rw [h₁,h₂]
  rw [integral_add ((row_integrable hp.continuous _).const_mul _)
    ((row_integrable hp.continuous _).const_mul _),integral_add ((hi _).const_mul _)
    ((hi _).const_mul _),integral_const_mul,integral_const_mul,integral_const_mul,
    integral_const_mul,hat_parts hp,hat_parts hp]
  ring

end CNSAV.Experiment
