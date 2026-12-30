import CNSAV.KernelAction
import CNSAV.FreeTransfer

/-! Classical differentiation of convolution and compact translated scalar tests. -/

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
variable (a : Kernel k)
include a

/-- Classical derivative computed with the derivative on the kernel.
Mathlib differentiates the convolution in the space of linear maps. -/
theorem Kernel.derivative (X : Whole E) (t v : Plane) :
    fderiv ℝ (convolve k X) t v=convolve (fun z => fderiv ℝ k z v) X t := by
  let L : ℝ →L[ℝ] E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℝ
  have h := (Lp.memLp X).locallyIntegrable (by norm_num)
  have hd := a.compact.hasFDerivAt_convolution_left L (a.smooth.of_le (by simp)) h t
  have hi := (a.compact.fderiv ℝ).convolutionExists_left (L.precompL Plane)
    (a.smooth.continuous_fderiv (by simp)) h t
  change fderiv ℝ (convolution k X L volume) t v=_
  rw [hd.fderiv,convolution_def,ContinuousLinearMap.integral_apply hi]
  rfl

/-- The component of a convolution is the scalar integral in the
translated-kernel representation. -/
theorem Kernel.component {ι : Type*} [Fintype ι] (X : Whole (EuclideanSpace ℝ ι))
    (t : Plane) (i : ι) : convolve k X t i=∫ p, k (t-p)*X p i := by
  rw [convolve_swap]
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (a.integrable_swap X t)).symm

/-- The reflected translate of the kernel is a compact scalar test. -/
theorem Kernel.reflection (t : Plane) : TestOn univ (fun z => k (t-z)) := by
  refine ⟨a.smooth.comp (contDiff_const.sub contDiff_id),?_,subset_univ _⟩
  have he : (fun z => k (t-z))=k ∘ ((Homeomorph.neg Plane).trans (Homeomorph.addLeft t)) := by
    funext z
    exact congrArg k (sub_eq_add_neg _ _)
  rw [he]
  exact a.compact.comp_homeomorph _

/-- The minus from differentiating a reflected kernel cancels the
one in distributional integration by parts. -/
theorem Kernel.reflection_derivative (t z v : Plane) :
    fderiv ℝ (fun p => k (t-p)) z v= -fderiv ℝ k (t-z) v := by
  have h : HasFDerivAt (fun p => t-p) (-(ContinuousLinearMap.id ℝ Plane)) z :=
    (hasFDerivAt_id z).const_sub _
  change fderiv ℝ (k ∘ fun p => t-p) z v=_
  rw [((a.smooth.differentiable (by simp) _).hasFDerivAt.comp z h).fderiv,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.id_apply,map_neg]

/-- The Jacobian of the smooth convolution is the componentwise
convolution of the distributional gradient when that gradient is L². -/
theorem Kernel.move_derivative (hx : x ∈ wholeFirst.space) :
    jacobian (convolve k x)=convolve k (wholeGradient x) := by
  funext t
  ext ⟨i,j⟩
  rw [jacobian_apply,a.derivative,(a.along _).component,a.component]
  have h := whole_graph.spec hx i j _ (a.reflection t)
  simp only [a.reflection_derivative,neg_mul,integral_neg,neg_neg] at h
  exact h.symm

end CNSAV.Domain
