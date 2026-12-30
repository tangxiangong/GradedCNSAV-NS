import CNSAV.SegmentCost

/-! Approximation of interior weak scalar gradients by smooth functions up to the boundary of a convex polygon. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {x y z c : Plane} {φ : Plane → ℝ} {f : Plane → Plane}
    {s t a C : ℝ} {p q : Scalar Ω} {u v : Velocity Ω} {B : Radii Ω}

namespace InteriorZoom

/-- Pull back the smoothed zero extension and restrict to the original domain. -/
noncomputable def approx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : Radii Ω) (n : ℕ) (w : Mass Ω E) :=
  localize Ω E (samples B.center B.a n (spread Ω E w))

/-- Smooth representative on the domain including the contracted boundary. -/
theorem approx_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : Radii Ω) (n : ℕ) (w : Mass Ω E) :
    approx B n w =ᵐ[area Ω] smooth B.center B.a n (spread Ω E w) :=
  (localize_ae Ω _).trans (ae_restrict_of_ae (samples_ae B.center B.pos n _))

/-- Strong mass convergence of restrictions on the physical polygon. -/
theorem approx_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (B : Radii Ω) (w : Mass Ω E) :
    Tendsto (fun n => approx B n w) atTop (𝓝 w) := by
  have h := ((localize Ω E).continuous.tendsto _).comp
    (samples_limit B.center B.pos (spread Ω E w))
  rw [localize_spread] at h
  exact h

private theorem interior_partial (hp : p ∈ scalarFirst Ω false) (j : Fin 2) :
    Partial Ω.region (axis j) (spread Ω ℝ p)
      (fun x => spread Ω Plane (gradQ Ω p) x j) := by
  have h : Partial Ω.region (axis j) (rep p) (rep (coord Ω j (gradQ Ω p))) :=
    (scalarGradient Ω false).spec hp j
  apply h.localize Ω.isOpen Subset.rfl (ae_restrict_of_ae (spread_ae p).symm)
  filter_upwards [ae_restrict_of_ae (coord_rep (gradQ Ω p) j),
    ae_restrict_of_ae (spread_ae (gradQ Ω p))] with x he hx
  rw [he,hx]

/-- On the physical domain, the exact derivative of a contracted scalar
equals the corresponding contraction factor times the smoothed gradient. -/
theorem approx_gradient (B : Radii Ω) (hp : p ∈ scalarFirst Ω false) (n : ℕ)
    (hx : x ∈ Ω.region) :
    nabla (smooth B.center B.a n (spread Ω ℝ p)) x=
      factor n • smooth B.center B.a n (spread Ω Plane (gradQ Ω p)) x := by
  have hi : ball B.center (2*B.a) ⊆ interior Ω.region := by
    rw [Ω.isOpen.interior_eq]
    exact B.inside
  have ht := margin Ω.convex B.pos hi n hx
  rw [Ω.isOpen.interior_eq] at ht
  have m := scaled_density (radius_pos B.pos n)
  have hd := ((m.smoothing (spread Ω ℝ p)).differentiable (by simp) _).hasFDerivAt.comp x
    (zoom_fderiv B.center (factor n) x)
  ext j
  have he := interior_partial hp j _ (m.test_on ht)
  simp only [m.toKernel.reflection_derivative,neg_mul,integral_neg,neg_neg] at he
  rw [nabla_apply,smooth,smooth,Function.comp_apply,hd.fderiv,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply,map_smul,PiLp.smul_apply,smul_eq_mul,smul_eq_mul,
    m.toKernel.component,he,m.toKernel.derivative,convolve_swap]
  rfl

end InteriorZoom

end CNSAV.Domain
