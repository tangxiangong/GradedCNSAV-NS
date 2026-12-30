import CNSAV.VertexSlope

/-! Integrated physical gradient error on a triangle, with a shape-dependent constant. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {n : ℕ} {h A κ C : ℝ} {mesh : Triangulation Ω n h A}
    {T : Triangle} {E : Type*} [NormedAddCommGroup E]
    {d : Plane → E} {q : Plane → Plane → E} {x y : Plane}
namespace Vertex
variable {f p : Plane → Plane} {g : Plane → Tensor} {M : ℝ}
    {u v : Velocity Ω} {w : MatrixField Ω} {i : Fin n}

/-- Local squared norm of the actual weak mass error. The inverse
edge factor is cancelled against two of the four diameter powers. -/
theorem estimate {e : Plane → Tensor} (shape : T.Shape h κ)
    (hd : Metric.diam T.domain.region ≤ h) (hc : 0 ≤ C)
    (hi : Integrable (fun x => ‖e x‖^2) (area T.domain))
    (he : e =ᵐ[area T.domain] (fun x => jacobian (T.interpolate f) x-g x))
    (ha : ∀ z ∈ T.map '' vertices, Integrable (fun x => ‖defect f g x z‖^2) (area T.domain) ∧
      (∫ x, ‖defect f g x z‖^2 ∂area T.domain) ≤ (Metric.diam T.domain.region)^4*C) :
    (∫ x, ‖e x‖^2 ∂area T.domain) ≤ (14*κ*h)^2*C := by
  obtain ⟨hj,hb⟩ := integral_loss (q := defect f g) ha
  have hm := hj.const_mul (64*(κ/h)^2)
  refine (integral_mono_ae hi hm (he.mono fun x hx => ?_)).trans ?_
  · change ‖e x‖^2 ≤ _
    rw [hx]
    exact slope shape f g x
  · rw [integral_const_mul]
    have hh := shape.pos
    have ht := hb.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ Metric.diam_nonneg hd 4) hc)
      (by norm_num : (0:ℝ) ≤ 3))
    apply (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 64*(κ/h)^2)).trans
    rw [show 64*(κ/h)^2*(3*(h^4*C))=192*(κ*h)^2*C by field_simp; ring]
    nlinarith only [show 0 ≤ (κ*h)^2*C by positivity]

end Vertex

end CNSAV.Domain
