import CNSAV.PlaneMultiplication
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Closure of whole-plane Lebesgue bounds in the L² topology. The endpoint need not have any prior integrability at the new exponent. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace Potential
variable {s C : ℝ} {v w : Whole Plane} {F₁ : ℕ → Whole Plane}

/-- Pass a varying family of Lᵖ bounds to an L² limit using a single
almost everywhere convergent subsequence and Fatou's lemma. -/
theorem lp_limit {b : ℕ → ℝ} (h₁ : ∀ n, MemLp (F₁ n) (index s) volume)
    (h₂ : ∀ n, planeLp s (F₁ n) ≤ b n)
    (ht : Tendsto F₁ atTop (𝓝 w)) (hb : Tendsto b atTop (𝓝 C)) :
    MemLp w (index s) volume ∧ planeLp s w ≤ C := by
  obtain ⟨σ,hσ,he⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have hp (n) : 0 ≤ b n := ENNReal.toReal_nonneg.trans (h₂ n)
  have hu : eLpNorm w (index s) volume ≤ ENNReal.ofReal C := by
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => (h₁ (σ n)).1) _ he).trans ?_
    rw [← (ENNReal.tendsto_ofReal (hb.comp hσ.tendsto_atTop)).liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall (fun n =>
      (ENNReal.le_ofReal_iff_toReal_le (h₁ (σ n)).2.ne (hp _)).mpr (h₂ _)))
  exact ⟨⟨(Lp.stronglyMeasurable w).aestronglyMeasurable,hu.trans_lt ENNReal.ofReal_lt_top⟩,
    ENNReal.toReal_le_of_le_ofReal (ge_of_tendsto' hb hp) hu⟩

/-- The unweighted Lᵖ norm varies subadditively under differences.
Membership statements justify all passages to real norms on the plane. -/
theorem lp_diff (hs : s ≤ 1) (hw : MemLp w (index s) volume)
    (hd : MemLp (v-w : Whole Plane) (index s) volume) :
    planeLp s v ≤ planeLp s w+planeLp s (v-w) := by
  have h : planeLp s (w+(v-w)) ≤ planeLp s w+planeLp s (v-w) := by
    simp only [planeLp,eLpNorm_congr_ae (Lp.coeFn_add w (v-w))]
    rw [← ENNReal.toReal_add hw.2.ne hd.2.ne]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hw.2.ne,hd.2.ne⟩)
      (eLpNorm_add_le hw.1 hd.1 (index_ge hs))
  simpa using h

end Potential

end CNSAV.Domain
