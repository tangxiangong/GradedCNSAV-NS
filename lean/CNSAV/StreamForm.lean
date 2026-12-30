import CNSAV.RadialPrimitive
import CNSAV.Directional
import CNSAV.PlaneSolenoidal

/-! From a smooth solenoidal test field to a plane primitive with the prescribed two partials. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {φ ψ : Plane → ℝ} {f k : Plane → Plane}
open Metric
variable {L : Plane → Plane →L[ℝ] ℝ} {x y z : Plane} {s t : ℝ}

/-- A smooth compactly supported member of the physical solenoidal
space satisfies the pointwise equation on the entire plane. -/
theorem Test.solenoidal (hf : Test Ω f) (hu : hf.mass ∈ Domain.free Ω) : Solenoidal f := by
  have he := (spread_ae hf.mass).trans hf.representative
  have h := plane_free_iff.mp (spread_free (helm_fixed.mpr hu))
  have hz : DivIn univ f (fun _ => 0) := by
    intro φ hφ
    have hi := integral_congr_ae (he.mono (fun x hh => congrArg (fun y => ⟪Domain.nabla φ x,y⟫) hh))
    rw [← hi,h φ hφ]
    simp
  have hc (i : Fin 2) : Continuous (fun x => fderiv ℝ f x (axis i) i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      ((hf.smooth.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hd : Continuous (divPoint f) := (hc 0).add (hc 1)
  have hh := hz.identify (smooth_divergence hf.smooth) isOpen_univ (integrable_zero _ _ _) hd
  exact fun x => Measure.eqOn_open_of_ae_eq hh.symm isOpen_univ hd.continuousOn
    continuousOn_const (mem_univ x)

/-- The one-form with coordinate coefficients (f₂,−f₁) has the
orientation of the gradient of the scalar stream. -/
noncomputable def streamForm : Plane →L[ℝ] Plane →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (EuclideanSpace.proj 0)-
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (EuclideanSpace.proj 1)

/-- Explicit evaluation on two vectors. -/
theorem streamForm_apply (x y : Plane) : streamForm x y=x 1*y 0-x 0*y 1 := rfl

/-- The only antisymmetric entry of the derivative vanishes by
the classical divergence identity. -/
theorem stream_symmetric (hf : ContDiff ℝ ∞ f) (h : Solenoidal f) (x y z : Plane) :
    fderiv ℝ (streamForm ∘ f) x y z=fderiv ℝ (streamForm ∘ f) x z y := by
  rw [(streamForm.hasFDerivAt.comp x (hf.differentiable (by simp) x).hasFDerivAt).fderiv]
  change streamForm (fderiv ℝ f x y) z=streamForm (fderiv ℝ f x z) y
  have he (w : Plane) : fderiv ℝ f x w =
      w 0 • fderiv ℝ f x (axis 0)+w 1 • fderiv ℝ f x (axis 1) := by
    rw [← map_smul,← map_smul,← map_add,axis_expansion]
  rw [he y,he z,streamForm_apply,streamForm_apply]
  have h₁ := eq_neg_of_add_eq_zero_left (h x)
  simp [h₁]
  ring

/-- Global smooth primitive. Its additive constant will be fixed
outside the convex hull of the support. -/
theorem stream_primitive (hf : ContDiff ℝ ∞ f) (h : Solenoidal f) :
    ∃ φ : Plane → ℝ, ContDiff ℝ ∞ φ ∧ ∀ x, HasFDerivAt φ (streamForm (f x)) x :=
  ⟨_,radial_smooth (streamForm.contDiff.comp hf) (stream_symmetric hf h),
    radial_derivative (streamForm.contDiff.comp hf) (stream_symmetric hf h)⟩

end CNSAV.Domain
