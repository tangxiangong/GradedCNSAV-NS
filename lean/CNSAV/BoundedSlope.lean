import CNSAV.ConstantInterior
import CNSAV.WeakCell

/-! Pointwise Lipschitz inequalities on a full-measure subset for scalar fields with bounded interior weak differential. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {x y z c : Plane} {φ : Plane → ℝ} {f : Plane → Plane}
    {s t a C : ℝ} {p q : Scalar Ω} {u v : Velocity Ω} {B : Radii Ω}
variable {n : ℕ} {h A κ : ℝ} {mesh : Triangulation Ω n h A}
    {T U : Triangle} {i j : Fin n} {ψ : Plane → ℝ} {r d M : ℝ}
    {b g w : Plane} {e : Element} {k : Plane → ℝ}
    {X : Whole ℝ} {G : Whole (Plane →L[ℝ] ℝ)}
namespace Mixed

/-- A probability kernel preserves a bound on the interior derivative
where its support stays in the domain. -/
theorem mollified_bound (hk : Mollifier s k) (hd : WeakDerivative Ω.region X G)
    (hc : 0 ≤ C) (hg : ∀ᵐ x ∂volume, ‖G x‖ ≤ C)
    (hx : x ∈ buffered Ω.region s) : ‖fderiv ℝ (convolve k X) x‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro v
  have ht := hk.test_on hx
  have he := weak_iff.mp hd _ ht v
  simp only [hk.toKernel.reflection_derivative,neg_smul,integral_neg,neg_neg] at he
  rw [hk.toKernel.derivative,convolve_swap,← he]
  have hi : Integrable (fun z => k (x-z)) :=
    ht.1.continuous.integrable_of_hasCompactSupport ht.2.1
  have hb := hi.mul_const (C*‖v‖)
  refine (norm_integral_le_of_norm_le hb ?_).trans ?_
  · filter_upwards [hg] with z hz
    rw [norm_smul,Real.norm_of_nonneg (hk.positive _)]
    exact mul_le_mul_of_nonneg_left (((G z).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hz (norm_nonneg _))) (hk.positive _)
  · rw [integral_mul_const,integral_sub_left_eq_self,hk.unit,one_mul]

/-- Use a common almost everywhere convergent subsequence and convexity.
The inequality holds simultaneously on one set of full measure. -/
theorem full_lipschitz (hd : WeakDerivative Ω.region X G)
    (hc : 0 ≤ C) (hg : ∀ᵐ x ∂volume, ‖G x‖ ≤ C) :
    ∃ S : Set Plane, (∀ᵐ x ∂volume, x ∈ S) ∧
      ∀ x ∈ Ω.region, x ∈ S → ∀ y ∈ Ω.region, y ∈ S → ‖X x-X y‖ ≤ C*‖x-y‖ := by
  obtain ⟨r,hp,hr,h⟩ := convolution_subsequence X
  let f := fun n => convolve (scaledDensity (r n)) X
  refine ⟨{z | Tendsto (fun n => f n z) atTop (𝓝 (X z))},h,?_⟩
  intro x hx px y hy py
  apply le_of_tendsto ((show Tendsto (fun n => f n x) atTop (𝓝 (X x)) from px).sub
    (show Tendsto (fun n => f n y) atTop (𝓝 (X y)) from py)).norm
  filter_upwards [hr.eventually (buffered_eventually Ω.isOpen hx),
    hr.eventually (buffered_eventually Ω.isOpen hy)] with n h₁ h₂
  have a := scaled_density (hp n)
  exact (buffered_convex Ω.convex (r n)).norm_image_sub_le_of_norm_fderiv_le
    (fun t _ => (a.toKernel.smoothing X).differentiable (by simp) t)
    (fun _ ht => mollified_bound a hd hc hg ht) h₂ h₁

end Mixed

end CNSAV.Domain
