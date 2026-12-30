import CNSAV.KernelYoung
import CNSAV.Translation
import Mathlib.Analysis.Convolution

/-! Actual scalar convolution on plane mass fields and its L¹ × L² bound. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ} {hs : strong Ω ≤ bounded Ω}
variable {x y z : Whole Plane} {G H : Whole Tensor} {φ : Plane → ℝ} {f : Plane → Plane}
variable {c t : Plane} {s d : ℝ} {B : Radii Ω}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {k l : Plane → ℝ} {X Y : Whole E}

/-- Smooth compact scalar kernels. No sign or normalization is needed
for the operator construction or the estimate for derivatives. -/
structure Kernel (k : Plane → ℝ) : Prop where
  /-- Smooth on the full plane. -/
  smooth : ContDiff ℝ ∞ k
  /-- Compactly supported. -/
  compact : HasCompactSupport k

/-- L¹ norm of a convolution kernel. -/
noncomputable def weight (k : Plane → ℝ) := ∫ p, ‖k p‖

/-- Classical representative of convolution by a scalar kernel. -/
noncomputable def convolve (k : Plane → ℝ) (x : Whole E) :=
  MeasureTheory.convolution k x (ContinuousLinearMap.lsmul ℝ ℝ) volume

/-- Evaluation with the spatial variable on the L² field. -/
theorem convolve_apply (k : Plane → ℝ) (x : Whole E) (t : Plane) :
    convolve k x t=∫ p, k p • x (t-p) := convolution_lsmul

/-- Evaluation with the spatial variable on the smooth kernel. -/
theorem convolve_swap (k : Plane → ℝ) (x : Whole E) (t : Plane) :
    convolve k x t=∫ p, k (t-p) • x p := convolution_lsmul_swap

variable (a : Kernel k)
include a

/-- The kernel has finite mass in L¹. -/
theorem Kernel.integrable : Integrable k :=
  a.smooth.continuous.integrable_of_hasCompactSupport a.compact

/-- Local integrability of the field suffices for the pointwise
convolution to exist at every point. -/
theorem Kernel.at_point (X : Whole E) (t : Plane) :
    Integrable (fun p => k p • X (t-p)) :=
  a.compact.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) a.smooth.continuous
    ((Lp.memLp X).locallyIntegrable (by norm_num)) t

/-- Smoothness on the whole plane, including outside the support
of the field. -/
theorem Kernel.smoothing (X : Whole E) : ContDiff ℝ ∞ (convolve k X) :=
  a.compact.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    a.smooth ((Lp.memLp X).locallyIntegrable (by norm_num))

/-- Young's inequality for the actual convolution representative. -/
theorem Kernel.young (X : Whole E) :
    ∃ h : MemLp (convolve k X) 2 volume, ‖h.toLp _‖ ≤ weight k*‖X‖ := by
  have hm (p : Plane) : MemLp (fun z => X (z-p)) 2 volume :=
    (Lp.memLp X).comp_measurePreserving (measurePreserving_sub_right volume p)
  have hr (p : Plane) : ‖(hm p).toLp _‖=‖X‖ := by
    have he : (hm p).toLp _=shift E (-p) X := by
      apply Lp.ext
      apply (hm p).coeFn_toLp.trans
      simpa only [sub_eq_add_neg] using (shift_ae (-p) X).symm
    rw [he,LinearIsometry.norm_map]
  exact kernel_young a.integrable a.smooth.continuous.stronglyMeasurable
    ((Lp.stronglyMeasurable X).comp_measurable (measurable_snd.sub measurable_fst))
    hm (fun p _ => (hr p).le) (a.at_point X) (norm_nonneg X)

/-- Actual mass element determined by the convolution. -/
noncomputable def Kernel.mass (a : Kernel k) (X : Whole E) : Whole E :=
  (a.young X).choose.toLp _

/-- Its L² representative agrees with the smooth convolution. -/
theorem Kernel.mass_ae (X : Whole E) : a.mass X =ᵐ[volume] convolve k X :=
  (a.young X).choose.coeFn_toLp

/-- The L² norm of a convolution is bounded by the kernel weight. -/
theorem Kernel.bound (X : Whole E) : ‖a.mass X‖ ≤ weight k*‖X‖ := (a.young X).choose_spec

end CNSAV.Domain
