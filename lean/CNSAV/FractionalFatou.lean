import CNSAV.FractionalDifference
import CNSAV.Bessel
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Closure of intrinsic fractional norm balls in the L² topology by subsequences and Fatou's lemma. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Plane}
  {r : ℝ} {f : ℕ → Lp E 2 μ} {x : Lp E 2 μ}

/-- Almost everywhere convergence on a single copy of the domain
implies almost everywhere convergence of the two-point jumps. -/
theorem jump_tendsto_ae (h : ∀ᵐ z ∂μ, Tendsto (fun n => f n z) atTop (𝓝 (x z))) (r : ℝ) :
    ∀ᵐ p ∂μ.prod μ, Tendsto (fun n => jump r (f n) p) atTop (𝓝 (jump r x p)) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
    Measure.quasiMeasurePreserving_snd.ae h] with p hp hq
  exact (hp.sub hq).const_smul _

/-- Each intrinsic ball is closed without any assumption about the
Sobolev membership of the L² limit. -/
theorem fractional_closed (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Plane) [SFinite μ] (r : ℝ) : ClosedBalls (fractionalClass E μ r) := by
  intro b
  apply IsSeqClosed.isClosed
  intro f x hf ht
  obtain ⟨φ,hφ,hg⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  let a (n : ℕ) := b-‖f (φ n)‖
  let J (n : ℕ) := jump r (f (φ n))
  have h₁ (n) : MemLp (J n) 2 (μ.prod μ) := fractional_mem.mp (hf (φ n)).1
  have h₂ (n) : (eLpNorm (J n) 2 (μ.prod μ)).toReal ≤ a n := by
    have h := (hf (φ n)).2
    rw [fractional_size (hf (φ n)).1] at h
    exact le_sub_iff_add_le'.mpr h
  have h₃ (n) : 0 ≤ a n := ENNReal.toReal_nonneg.trans (h₂ n)
  have h₄ : Tendsto a atTop (𝓝 (b-‖x‖)) := tendsto_const_nhds.sub
    (ht.norm.comp hφ.tendsto_atTop)
  have he : eLpNorm (jump r x) 2 (μ.prod μ) ≤ ENNReal.ofReal (b-‖x‖) := by
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => (h₁ n).1) _
      (jump_tendsto_ae (f := f ∘ φ) hg r)).trans ?_
    rw [← (ENNReal.tendsto_ofReal h₄).liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall (fun n =>
      (ENNReal.le_ofReal_iff_toReal_le (h₁ n).2.ne (h₃ n)).mpr (h₂ n)))
  have hx : x ∈ (fractionalClass E μ r).space := fractional_mem.mpr
    ⟨(jump_measurable r (Lp.stronglyMeasurable x)).aestronglyMeasurable,
      he.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hx,?_⟩
  rw [fractional_size hx]
  exact le_sub_iff_add_le'.mp (ENNReal.toReal_le_of_le_ofReal (ge_of_tendsto' h₄ h₃) he)

end CNSAV.Domain
