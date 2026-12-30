import CNSAV.PositiveProfile
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Translation and isotropic compression of the plane profiles.
The mass and Dirichlet scalings will use the dimension two Jacobian. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {φ ψ : Plane → ℝ} {f k : Plane → Plane}
open Metric
variable {c d : Plane} {r s : ℝ}

/-- Local coordinate of a point in the disk of center c and radius r. -/
noncomputable def localPoint (c : Plane) (r : ℝ) (x : Plane) := r⁻¹ • (x-c)

/-- Rescale a plane profile to a physical disk without altering
its amplitude. -/
noncomputable def compress (c : Plane) (r : ℝ) (f : Plane → Plane) :=
  f ∘ localPoint c r

/-- The affine local coordinate is smooth for any fixed parameters. -/
theorem localPoint_smooth (c : Plane) (r : ℝ) : ContDiff ℝ ∞ (localPoint c r) :=
  contDiff_const.smul (contDiff_id.sub contDiff_const)

/-- The closed support is contained in the open physical disk. -/
theorem Profile.support (h : Profile f) (c : Plane) (hr : 0 < r) :
    tsupport (compress c r f) ⊆ ball c r := by
  have he : tsupport (compress c r f) ⊆ localPoint c r ⁻¹' tsupport f :=
    closure_minimal (fun _ hx => subset_closure hx)
      ((isClosed_tsupport f).preimage (localPoint_smooth _ _).continuous)
  intro x hx
  have hx' := h.inside (he hx)
  rw [mem_ball,dist_zero_right,localPoint,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hr),inv_mul_lt_iff₀ hr,mul_one] at hx'
  rwa [mem_ball,dist_eq_norm]

/-- A physical test function as soon as the scaled disk is in Ω. -/
theorem Profile.test (h : Profile f) (hr : 0 < r) (hc : ball c r ⊆ Ω.region) :
    Test Ω (compress c r f) :=
  ⟨h.smooth.comp (localPoint_smooth _ _),(h.support c hr).trans hc⟩

/-- The affine derivative contributes one inverse power of the radius. -/
theorem compress_diff (hf : ContDiff ℝ ∞ f) (c x y : Plane) (r : ℝ) :
    fderiv ℝ (compress c r f) x y=r⁻¹ • fderiv ℝ f (localPoint c r x) y := by
  have hl : HasFDerivAt (localPoint c r) (r⁻¹ • ContinuousLinearMap.id ℝ Plane) x :=
    ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const c).const_smul r⁻¹
  have he := ((hf.differentiable (by simp) (localPoint c r x)).hasFDerivAt.comp x hl).fderiv
  rw [compress,he,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply,map_smul]

/-- Solenoidality is invariant under isotropic rescaling. -/
theorem Profile.compressed_solenoidal (h : Profile f) (c : Plane) (r : ℝ) :
    Solenoidal (compress c r f) := by
  intro x
  rw [compress_diff h.smooth,compress_diff h.smooth]
  change r⁻¹*fderiv ℝ f (localPoint c r x) (axis 0) 0+
    r⁻¹*fderiv ℝ f (localPoint c r x) (axis 1) 1=0
  rw [← mul_add,h.solenoidal,mul_zero]

/-- Exact Jacobian of a scaled profile. -/
theorem Profile.compressed_gradient (h : Profile f) (c x : Plane) (r : ℝ) :
    jacobian (compress c r f) x=r⁻¹ • jacobian f (localPoint c r x) := by
  ext ⟨i,j⟩
  rw [jacobian_apply,compress_diff h.smooth]
  rfl

/-- Change variables in the plane using invariance of Haar volume
under translations and the determinant of the scalar dilation. -/
theorem disk_integral (g : Plane → ℝ) (c : Plane) (hr : 0 < r) :
    (∫ x, g (localPoint c r x))=r^2*(∫ y, g y) := by
  have h₁ := integral_add_right_eq_self (μ := volume) (fun y : Plane => g (r⁻¹ • y)) (-c)
  have h₂ := Measure.integral_comp_inv_smul_of_nonneg volume g hr.le
  rw [finrank_euclideanSpace_fin,smul_eq_mul] at h₂
  simpa only [localPoint,sub_eq_add_neg] using h₁.trans h₂

end CNSAV.Domain
