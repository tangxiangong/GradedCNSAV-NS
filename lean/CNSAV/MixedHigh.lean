import CNSAV.RatioWitness

/-! Coercivity of the discrete velocity quotient in the complementary pressure regime, with the uniform bound selected before the mesh. -/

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
variable {P : ℝ}

/-- Reciprocal cost of controlling pressure gradients by the explicit
velocity tests. The coefficient depends only on the shape, reference
inverse, continuous test and cubic mean. -/
noncomputable def highCost (A P C : ℝ) :=
  (2*A*P)*(12*C)*(4*A)^2/meanBubble

/-- Multiplying the cost of the test by the pressure size absorbs the
two mesh-scaled gradient factors supplied by the lower bound. -/
theorem high_algebra (ha : 0 < A) (hp : 0 < P) (hc : 0 < C)
    (hm : 0 ≤ M) (hr : 0 ≤ r)
    (he : meanBubble*r^2 ≤ (4*A)^2*d) (hg : a ≤ 2*A*P*r) (hl : M ≤ 12*C*r) :
    a*M ≤ highCost A P C*d := by
  have hz := meanBubble_pos
  apply (mul_le_mul hg hl hm (by positivity)).trans
  unfold highCost
  rw [div_mul_eq_mul_div,le_div_iff₀ hz]
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ (2*A*P)*(12*C) by positivity)]

/-- A large pressure gradient is directly detected in the enriched part
of the velocity space. Both tests use the original signed divergence. -/
theorem large (hc : 0 < C) (ref : PolynomialConstant P) (hq : AffineScalar mesh q)
    (hn : q ≠ 0) (hr : InteriorRows mesh e) (hl : ‖q‖ ≤ 12*C*(h*‖gradQ Ω q‖)) :
    1/highCost A P C ≤ sSup (ratios mesh e q) := by
  obtain ⟨v,hv,hs,hp⟩ := test hq hr
  obtain ⟨i,_⟩ := mesh.largest
  have ha := zero_lt_one.trans_le (mesh.shape i).one
  have hb := zero_lt_one.trans_le ref.vector.one
  have hz := meanBubble_pos
  have hh : 0 < ‖q‖ := norm_pos_iff.mpr hn
  have h₁ : 0 < h*‖gradQ Ω q‖ := pos_of_mul_pos_right (hh.trans_le hl) (by positivity)
  have he := hp.energy hq
  have hd : 0 < ⟪gradQ Ω q,v⟫ := pos_of_mul_pos_right
    ((mul_pos hz (sq_pos_of_pos h₁)).trans_le he) (sq_nonneg _)
  have eq : ⟪divergence Ω (-v),q⟫=⟪gradQ Ω q,v⟫ := by
    rw [map_neg,inner_neg_left,by_parts hq hv,neg_neg]
  refine witness ((dir Ω).neg_mem hv) (reverse hs) (by unfold highCost; positivity)
    (eq.symm ▸ hd) ?_
  rw [map_neg,norm_neg,eq]
  exact high_algebra ha hb hc hh.le h₁.le he (hp.gradient hv hs ref) hl

end Mixed

end CNSAV.Domain
