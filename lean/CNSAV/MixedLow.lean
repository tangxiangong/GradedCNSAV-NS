import CNSAV.RatioWitness

/-! Control of the low-gradient part of the pressure supremum by disk averaging of a continuous divergence test. -/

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
namespace Mixed

/-- Quantitative continuous divergence test, with an arbitrary fixed
norm coefficient, before any finite element discretization. -/
def ContinuousTest (Ω : Polygon) (C : ℝ) :=
  ∀ q ∈ meanZero Ω, ∃ u ∈ dir Ω, ‖grad Ω u‖ ≤ C*‖q‖ ∧ ‖q‖^2 ≤ ⟪divergence Ω u,q⟫

/-- Integration by parts transfers the approximation error to one
derivative of the actual continuous affine pressure. -/
theorem displacement (hq : AffineScalar mesh q) (hu : u ∈ dir Ω) (hv : v ∈ dir Ω)
    (he : ‖u-v‖ ≤ 6*h*‖grad Ω u‖) (hb : ‖grad Ω u‖ ≤ C*‖q‖) :
    ⟪divergence Ω u,q⟫-⟪divergence Ω v,q⟫ ≤ (6*C*(h*‖gradQ Ω q‖))*‖q‖ := by
  rw [← inner_sub_left,← map_sub,by_parts hq ((dir Ω).sub_mem hu hv),← inner_neg_right]
  have hh := mesh.pos
  apply (real_inner_le_norm _ _).trans
  rw [norm_neg]
  exact (mul_le_mul_of_nonneg_left
    (he.trans (mul_le_mul_of_nonneg_left hb (by positivity))) (norm_nonneg _)).trans_eq (by ring)

/-- When the mesh-scaled pressure gradient is small, affine approximation
retains at least half the continuous pairing. -/
theorem small (ht : ContinuousTest Ω C) (hc : 0 < C) (hq : AffineScalar mesh q)
    (hm : q ∈ meanZero Ω) (hn : q ≠ 0) (e : Element)
    (hl : 12*C*(h*‖gradQ Ω q‖) ≤ ‖q‖) :
    1/(96*A*C) ≤ sSup (ratios mesh e q) := by
  obtain ⟨u,hu,hg,hd⟩ := ht q hm
  obtain ⟨v,hv,hp,he,hb⟩ := approximate mesh hu
  obtain ⟨i,_⟩ := mesh.largest
  have ha := zero_lt_one.trans_le (mesh.shape i).one
  have hh : 0 < ‖q‖ := norm_pos_iff.mpr hn
  have ht' : ‖q‖^2 ≤ 2*⟪divergence Ω v,q⟫ := by
    linarith only [displacement hq hu hv he hg,hd,mul_le_mul_of_nonneg_right hl hh.le]
  refine witness hv (contains e hp) (by positivity) (by nlinarith only [ht',sq_pos_of_pos hh]) ?_
  apply (mul_le_mul_of_nonneg_right (hb.trans (mul_le_mul_of_nonneg_left hg
    (by positivity))) hh.le).trans
  linarith only [mul_le_mul_of_nonneg_left ht' (mul_pos ha hc).le]

end Mixed

end CNSAV.Domain
