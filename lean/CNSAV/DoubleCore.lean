import CNSAV.FirstLow

/-! Passing from intrinsic convergence by smoothing to a compact smooth core. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace Upper
variable {r s d M C : ℝ} {p t : Plane} {k : Plane → ℝ} {x y : Whole Plane}

/-- If every smoothed field can separately be approximated in a
given norm, diagonal selection produces a compact smooth sequence. -/
theorem compact_selection {T : ClassNorm (Whole Plane)} (h : planeSmooth ≤ T.space)
    (hs : ∀ x ∈ T.space, ∀ s : ℝ, 0 < s → regularize Plane s x ∈ T.space)
    (hl : ∀ x ∈ T.space, Tendsto (fun s => T.size (regularize Plane s x-x)) (𝓝[>] 0) (𝓝 0))
    (ha : ∀ x ∈ T.space, ∀ s : ℝ, 0 < s → ∀ ε : ℝ, 0 < ε →
      ∃ y ∈ planeSmooth, T.size (y-regularize Plane s x) < ε) :
    Core T planeSmooth := by
  intro x hx
  have he (ε : ℝ) (hp : 0 < ε) : ∃ y ∈ planeSmooth, T.size (y-x)<ε := by
    obtain ⟨s,h₀,h₁⟩ := (eventually_mem_nhdsWithin.and
      ((hl x hx).eventually (gt_mem_nhds (half_pos hp)))).exists
    obtain ⟨y,hy,hh⟩ := ha x hx s h₀ _ (half_pos hp)
    have hm := hs x hx s h₀
    have ht := T.add _ (T.space.sub_mem (h hy) hm) _ (T.space.sub_mem hm hx)
    rw [sub_add_sub_cancel] at ht
    exact ⟨y,hy,ht.trans_lt ((add_lt_add hh h₁).trans_eq (add_halves _))⟩
  choose y hy ht using fun n => he _ (radiusSeq_pos n)
  exact ⟨y,hy,squeeze_zero (fun _ => T.nonneg _) (fun n => (ht n).le)
    (tendsto_nhds_of_tendsto_nhdsWithin radiusSeq_limit)⟩

/-- Every fixed compact smoothing kernel maps mass into the
fractional space with an explicit operator bound. -/
theorem kernel_low (hr : r ∈ Ioo (0:ℝ) 1) (a : Kernel k) (x : Whole Plane) :
    a.mass x ∈ (wholeLow r).space ∧
    (wholeLow r).size (a.mass x) ≤ firstCost r*(weight k+derivativeWeight k)*‖x‖ := by
  obtain ⟨hm,hb⟩ := a.gradient x
  obtain ⟨hl,he⟩ := first_low hr hm
  have hc : 0 ≤ firstCost r := by unfold firstCost; positivity
  rw [mul_assoc,add_mul]
  exact ⟨hl,he.trans (mul_le_mul_of_nonneg_left (add_le_add (a.bound _) hb) hc)⟩

end Upper

end CNSAV.Domain
