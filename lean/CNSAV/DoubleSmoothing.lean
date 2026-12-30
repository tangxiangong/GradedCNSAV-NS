import CNSAV.KernelJump
import CNSAV.TestLipschitz

/-! Pointwise comparison of mollifications at different radii by a common iterated average. -/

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
variable {M H₀ D : ℝ}

private theorem associate (a : Kernel k) (b : Kernel l) (x : Whole Plane) (t : Plane) :
    convolution (convolution k l (ContinuousLinearMap.mul ℝ ℝ) volume) x
      (ContinuousLinearMap.lsmul ℝ ℝ) volume t =
      ∫ p, k p • convolve l x (t-p) := by
  let L : ℝ →L[ℝ] Plane →L[ℝ] Plane := ContinuousLinearMap.lsmul ℝ ℝ
  let B := ContinuousLinearMap.mul ℝ ℝ
  have h := (Lp.memLp x).norm.locallyIntegrable (by norm_num)
  have hn := b.compact.norm.continuous_convolution_left B b.smooth.continuous.norm h
  have he (r s : ℝ) (z : Plane) : L (B r s) z=L r (L s z) := mul_smul r s z
  exact convolution_assoc B L L L he a.integrable.1 b.integrable.1 (Lp.aestronglyMeasurable x)
    (Eventually.of_forall (a.compact.convolutionExists_left B a.smooth.continuous
      b.integrable.locallyIntegrable))
    (Eventually.of_forall (b.compact.norm.convolutionExists_left B b.smooth.continuous.norm h))
    (a.compact.norm.convolutionExists_left B a.smooth.continuous.norm hn.locallyIntegrable t)

/-- The two iterated averages agree at every point, even for rough
mass data. Compact support is required only of the kernels. -/
theorem Kernel.interchange (a : Kernel k) (b : Kernel l) (x : Whole Plane) (t : Plane) :
    (∫ p, k p • convolve l x (t-p)) = ∫ p, l p • convolve k x (t-p) := by
  have he : convolution k l (ContinuousLinearMap.mul ℝ ℝ) volume =
      convolution l k (ContinuousLinearMap.mul ℝ ℝ) volume := by
    funext p
    rw [convolution_mul,convolution_mul_swap]
    exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)
  rw [← associate a b,← associate b a,he]

/-- The average of a globally Lipschitz smooth vector differs from
its value by at most the radius times the derivative bound. -/
theorem Mollifier.offset (a : Mollifier s k) (hf : ContDiff ℝ ∞ f)
    (hd : ∀ p, ‖fderiv ℝ f p‖ ≤ D) (t : Plane) :
    ‖f t-∫ p, k p • f (t-p)‖ ≤ D*s := by
  have hi : Integrable (fun p => k p • f (t-p)) :=
    a.compact.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      a.smooth.continuous hf.continuous.locallyIntegrable t
  have h₀ : 0 ≤ D := (norm_nonneg _).trans (hd t)
  have hj := a.integrable.smul_const (f t)
  have he : f t-∫ p, k p • f (t-p) = ∫ p, k p • f t-k p • f (t-p) := by
    rw [integral_sub hj hi,integral_smul_const,a.unit,one_smul]
  rw [he]
  have hw : (∫ p, ‖k p‖)=1 := a.weight_one
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono (hj.sub hi).norm (a.integrable.norm.mul_const (D*s)) ?_).trans_eq
    (by rw [integral_mul_const,hw,one_mul]))
  intro p
  simp only [Pi.sub_apply,← smul_sub,norm_smul]
  by_cases h : k p=0
  · simp [h]
  have hu := (convex_univ (𝕜 := ℝ) (E := Plane)).norm_image_sub_le_of_norm_fderiv_le
    (fun p _ => hf.differentiable (by simp) p) (fun p _ => hd p)
    (mem_univ (t-p)) (mem_univ t)
  rw [sub_sub_cancel] at hu
  exact mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_left (a.radius p h) h₀))
    (norm_nonneg _)

end CNSAV.Domain
