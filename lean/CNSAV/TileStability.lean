import CNSAV.PairedBounds

/-! A single mixed stability constant on all physical experimental meshes for both elements. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
variable {i j k m n : ℕ} {x y z : Plane} {r s t a b c : ℝ} {φ ψ : Plane → ℝ}
    {T : Triangle} {Ω : Polygon}
namespace Tile
variable {u v : Tile m} {l : Fin 3}
open Domain.Mixed FEM.Fan
variable {g : Tile m → Plane} {Y : Plane → ℝ} {q : Scalar box} {w : Velocity box}

variable {P C : ℝ}

/-- The enriched test detects the gradient-dominated regime, with a
mesh-independent coefficient and the original signed pressure pairing. -/
theorem detects (hm : 2 ≤ m) (hc : 0 < C) (ref : PolynomialConstant P)
    (hq : AffineScalar (mesh (by omega : 0 < m)) q) (hn : q ≠ 0)
    (hl : ‖q‖ ≤ 12*C*(size m*‖gradQ box q‖)) :
    1/(highCost shapeBound (3*P) C*3) ≤
      sSup (ratios (mesh (by omega : 0 < m)) .taylorHood q) := by
  have hp : 0 < m := by omega
  obtain ⟨w,hw,hs,Y,g,h⟩ := paired_test hp hq
  have ha := zero_lt_one.trans_le shape_one
  have hb := zero_lt_one.trans_le ref.vector.one
  have hz := meanBubble_pos
  have hh : 0 < ‖q‖ := norm_pos_iff.mpr hn
  have hr : 0 < size m*‖gradQ box q‖ := pos_of_mul_pos_right (hh.trans_le hl) (by positivity)
  have he := h.energy hm
  have hd : 0 < ⟪gradQ box q,w⟫ := pos_of_mul_pos_right
    ((mul_pos hz (sq_pos_of_pos hr)).trans_le he) (by positivity)
  have eq : ⟪divergence box (-w),q⟫=⟪gradQ box q,w⟫ := by
    rw [map_neg,inner_neg_left,by_parts hq hw,neg_neg]
  refine witness ((dir box).neg_mem hw) (Mixed.reverse hs) (by unfold highCost; positivity)
    (eq.symm ▸ hd) ?_
  rw [map_neg,norm_neg,eq,mul_assoc (highCost _ _ _)]
  rw [mul_comm 3 ((4*shapeBound)^2),mul_assoc] at he
  exact high_algebra ha (by positivity : 0 < 3*P) hc hh.le hr.le he
    (h.gradient_bound hp hw hs ref) hl

/-- Both Taylor–Hood and MINI are uniformly stable on the physical
tiling. The constant precedes all subdivision counts and element choices. -/
theorem stable :
    ∃ β : ℝ, 0 < β ∧ ∀ (e : Element) (m : ℕ) (hm : 2 ≤ m),
      InfSup (mesh (by omega : 0 < m)) e β := by
  obtain ⟨b,hb,h⟩ := Mixed.uniform box shape_one
  obtain ⟨C,hc,ht⟩ := continuous_divergence box
  obtain ⟨P,ref⟩ := polynomial_constant
  have ha := zero_lt_one.trans_le shape_one
  have hp := zero_lt_one.trans_le ref.vector.one
  have hz := meanBubble_pos
  have hk : 0 < highCost shapeBound (3*P) C := by unfold highCost; positivity
  refine ⟨min b (min (1/(96*shapeBound*C)) (1/(highCost shapeBound (3*P) C*3))),
    by positivity,?_⟩
  intro e m hm q hq hq₀ hn
  cases e with
  | mini =>
    exact (min_le_left _ _).trans
      (h .mini _ _ (mesh (by omega : 0 < m)) (by intro he; cases he) q hq hq₀ hn)
  | taylorHood =>
    apply (min_le_right _ _).trans
    rcases le_total (12*C*(size m*‖gradQ box q‖)) ‖q‖ with hl|hl
    · exact (min_le_left _ _).trans (small ht hc hq hq₀ hn _ hl)
    · exact (min_le_right _ _).trans (detects hm hc ref hq hn hl)

end Tile

end CNSAV.Experiment
