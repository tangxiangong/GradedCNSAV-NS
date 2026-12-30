import CNSAV.InteriorZoom
import CNSAV.SmoothFlux

/-! The contracted divergence equation with its exact affine scale factor. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X Y : Whole E} {p : Plane → E} {s r : ℕ → ℝ} {c x : Plane}
variable {T : Triangle} {f : Plane → Plane} {δ k : Plane → ℝ}
    {K O : Set Plane} {R a b : ℝ} {u v z : Plane} {F : Whole Plane} {D : Whole ℝ}

/-- Weak divergence on the open set can be tested by a reflected kernel
at every center with sufficient clearance. -/
theorem Mollifier.divergence_on (m : Mollifier R k) (h : DivIn O F D)
    (hx : x ∈ buffered O R) :
    divPoint (convolve k F) x=convolve k D x := by
  have hi (j : Fin 2) : Integrable (fun p => fderiv ℝ k (x-p) (axis j)*F p j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp
      ((m.toKernel.along (axis j)).integrable_swap F x)
  rw [divPoint,m.toKernel.derivative,m.toKernel.derivative,(m.toKernel.along _).component,
    (m.toKernel.along _).component,← integral_add (hi 0) (hi 1),convolve_swap k D]
  simp only [smul_eq_mul,h _ (m.test_on hx),← integral_neg]
  apply integral_congr_ae
  filter_upwards with p
  simp only [PiLp.inner_apply,Fin.sum_univ_two,nabla_apply,m.toKernel.reflection_derivative,
    RCLike.inner_apply,conj_trivial]
  ring

/-- The identity extends to the closed cell after inward scaling. -/
theorem InteriorZoom.divergence (hk : Convex ℝ K) (hR : 0 < R)
    (hi : ball c (2*R) ⊆ interior K) (h : DivIn (interior K) F D)
    (n : ℕ) (hx : x ∈ K) :
    divPoint (smooth c R n F) x=factor n*smooth c R n D x := by
  have m := scaled_density (radius_pos hR n)
  have hd := ((m.smoothing F).differentiable (by simp) _).hasFDerivAt.comp x
    (zoom_fderiv c (factor n) x)
  rw [smooth,smooth,Function.comp_apply,← m.divergence_on h (margin hk hR hi n hx)]
  simp only [divPoint,hd.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply,map_smul,PiLp.smul_apply,smul_eq_mul,mul_add]

end CNSAV.Domain
