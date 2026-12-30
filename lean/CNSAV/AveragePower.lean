import CNSAV.SmoothMaximum
import CNSAV.CriticalEmbedding

/-! Pointwise estimates for probability averages of fields in a general finite Lebesgue class. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace Upper
variable {r s d M C : ℝ} {p t : Plane} {k : Plane → ℝ} {x y : Whole Plane}
variable {a b c P D : ℝ} {G : Whole Tensor}
open Critical

private theorem threshold (ha : 0 < a) (hb : 0 ≤ b) (hp : 1 ≤ P) :
    a^(P-1)*b ≤ a^P+b^P := by
  rcases le_total b a with h|h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [Real.rpow_sub_one ha.ne']
    exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ a^P/a)).trans_eq
      (div_mul_cancel₀ _ ha.ne')
  apply le_add_of_nonneg_of_le (by positivity)
  refine (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow ha.le h (sub_nonneg.mpr hp)) hb).trans_eq ?_
  rw [Real.rpow_sub_one (ha.trans_le h).ne',div_mul_cancel₀ _ (ha.trans_le h).ne']

private theorem positive_average (h : Mollifier s k) (hm : ∀ p, ‖k p‖ ≤ M)
    (hp : 1 ≤ P) (ha : 0 < a) (hi : Integrable (fun z => ‖G z‖^P))
    (he : M*(∫ z, ‖G z‖^P) ≤ a^P) (t : Plane) :
    ‖convolve k G t‖ ≤ 2*a := by
  obtain ⟨hu,hb⟩ := reflected_bound (X := G) (F := fun z => ‖z‖^P)
    hi (fun _ => by positivity) hm h.toKernel t
  have ht := (h.at_point G t).norm
  have hf : Integrable (fun p => ‖k p‖*a^P + ‖k p‖*‖G (t-p)‖^P) :=
    (h.integrable.norm.mul_const _).add hu
  have hl : (∫ p, a^(P-1)*‖k p • G (t-p)‖) ≤
      ∫ p, ‖k p‖*a^P+‖k p‖*‖G (t-p)‖^P := by
    apply integral_mono (ht.const_mul _) hf
    intro p
    change a^(P-1)*‖k p • G (t-p)‖ ≤ ‖k p‖*a^P+‖k p‖*‖G (t-p)‖^P
    rw [norm_smul,mul_left_comm,← mul_add]
    exact mul_le_mul_of_nonneg_left (threshold ha (norm_nonneg _) hp) (norm_nonneg _)
  have hw : (∫ p, ‖k p‖)=1 := h.weight_one
  rw [integral_const_mul,integral_add (h.integrable.norm.mul_const _) hu,
    integral_mul_const,hw,one_mul] at hl
  rw [convolve_apply]
  apply (norm_integral_le_integral_norm _).trans
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos ha (P-1))
  refine (hl.trans (add_le_add le_rfl (hb.trans he))).trans_eq ?_
  rw [Real.rpow_sub_one ha.ne',show a^P/a*(2*a)=2*(a^P/a*a) by ring,
    div_mul_cancel₀ _ ha.ne',two_mul]

/-- Pointwise control without a lower bound on the data norm.
The compared power can be zero. -/
theorem average_power (h : Mollifier s k) (hm : ∀ p, ‖k p‖ ≤ M)
    (hp : 1 ≤ P) (ha : 0 ≤ a) (hi : Integrable (fun z => ‖G z‖^P))
    (he : M*(∫ z, ‖G z‖^P) ≤ a^P) (t : Plane) :
    ‖convolve k G t‖ ≤ 2*a := by
  by_contra! hn
  obtain ⟨b,hb,hb'⟩ := exists_between (show a < ‖convolve k G t‖/2 by linarith)
  have h₁ := positive_average h hm hp (ha.trans_lt hb) hi
    (he.trans (Real.rpow_le_rpow ha hb.le (by linarith))) t
  linarith

end Upper

end CNSAV.Domain
