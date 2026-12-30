import CNSAV.InteriorZoom
import CNSAV.ScaleLimit

/-! Mass and volume convergence of simultaneous smoothing and inward contraction. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X Y : Whole E} {p : Plane → E} {s r : ℕ → ℝ} {c x : Plane}
variable {T : Triangle} {f : Plane → Plane} {δ k : Plane → ℝ}
    {K O : Set Plane} {R a b : ℝ} {u v z : Plane} {F : Whole Plane} {D : Whole ℝ}

namespace InteriorZoom

/-- Mass class of the smooth contracted field. -/
noncomputable def samples (c : Plane) (R : ℝ) (n : ℕ) (X : Whole E) :=
  scaleAt c (factor n) E (regularize E (radius R n) X)

/-- The classical function indeed represents the contracted mass. -/
theorem samples_ae (c : Plane) (hR : 0 < R) (n : ℕ) (X : Whole E) :
    samples c R n X =ᵐ[volume] smooth c R n X := by
  rw [samples,regularize_eq (radius_pos hR n)]
  exact (scaleAt_ae c (positive n) _).trans
    ((zoom_quasi c (positive n)).ae_eq ((scaled_density (radius_pos hR n)).toKernel.mass_ae X))

/-- Uniformity of the pullback operator bound allows both parameters to vary together. -/
theorem samples_limit [CompleteSpace E] (c : Plane) (hR : 0 < R) (X : Whole E) :
    Tendsto (fun n => samples c R n X) atTop (𝓝 X) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have ht := (tendsto_iff_dist_tendsto_zero.mp
    ((regularize_limit X).comp (radius_limit hR))).const_mul 2
  have hu := ht.add (tendsto_iff_dist_tendsto_zero.mp (scale_limit c lower factor_limit X))
  rw [mul_zero,zero_add] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun n => dist_nonneg) (fun n => ?_)
  exact (dist_triangle _ (scaleAt c (factor n) E X) X).trans
    (add_le_add (scale_dist c (lower n) _ _) le_rfl)

/-- Against a finite-area indicator the strong limit gives convergence
of integrals over the open triangle. -/
theorem integral_limit (T : Triangle) (c : Plane) (hR : 0 < R) (D : Whole ℝ) :
    Tendsto (fun n => ∫ x in interior T.cell, smooth c R n D x) atTop
      (𝓝 (∫ x in interior T.cell, D x)) := by
  have he := isOpen_interior (s := T.cell) |>.measurableSet
  have hv : volume (interior T.cell) ≠ ⊤ :=
    ((measure_mono interior_subset).trans_lt T.compact.measure_lt_top).ne
  rw [← L2.inner_indicatorConstLp_one he hv D]
  apply ((tendsto_const_nhds (x := indicatorConstLp 2 he hv (1:ℝ))).inner
    (𝕜 := ℝ) (samples_limit c hR D)).congr'
  filter_upwards with n
  rw [L2.inner_indicatorConstLp_one]
  exact integral_congr_ae (ae_restrict_of_ae (samples_ae c hR n D))

end InteriorZoom

end CNSAV.Domain
