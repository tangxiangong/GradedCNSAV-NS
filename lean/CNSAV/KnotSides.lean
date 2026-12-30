import CNSAV.LinearHat

/-! Tangential jump criteria from the two one-sided traces at each breakpoint of a compact linear hat. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
variable {i j k m n : ℕ} {x y z : Plane} {r s t a b c : ℝ} {φ ψ : Plane → ℝ}
    {T : Triangle} {Ω : Polygon}

/-- Nonzero one-sided jump parallel to the prescribed physical
tangent v of the interface at the parameter value s. -/
def Tangential (f : ℝ → Plane) (s : ℝ) (v : Plane) : Prop :=
  ∃ p q, Tendsto f (𝓝[<] s) (𝓝 p) ∧ Tendsto f (𝓝[>] s) (𝓝 q) ∧
    q ≠ p ∧ ∃ c : ℝ, q-p=c • v

namespace Hat
variable (h : Hat)

/-- A breakpoint is the start, the peak or the end of the hat. -/
def knot (h : Hat) (s : ℝ) := s=h.a ∨ s=h.b ∨ s=h.c

/-- All breakpoints lie strictly inside the parameter interval. -/
theorem inside (hs : h.knot s) : s ∈ Ioo (0:ℝ) 1 := by
  rcases hs with rfl|rfl|rfl
  · exact ⟨h.left,h.up.trans (h.down.trans h.right)⟩
  · exact ⟨h.left.trans h.up,h.down.trans h.right⟩
  · exact ⟨h.left.trans (h.up.trans h.down),h.right⟩

/-- The values on the open support are strictly positive. -/
theorem positive (ht : t ∈ Ioo h.a h.c) : 0 < h.value t := by
  rcases le_or_gt t h.b with hb|hb
  · rw [(h.rising ht.1 hb).1]
    exact div_pos (sub_pos.mpr ht.1) (sub_pos.mpr h.up)
  · rw [(h.falling hb ht.2.le).1]
    exact div_pos (sub_pos.mpr ht.2) (sub_pos.mpr h.down)

/-- The left and right slope limits are distinct at all three knots. -/
theorem sides (hs : h.knot s) :
    ∃ l r : ℝ, Tendsto h.slope (𝓝[<] s) (𝓝 l) ∧ Tendsto h.slope (𝓝[>] s) (𝓝 r) ∧ r ≠ l := by
  have hp := inv_pos.mpr (sub_pos.mpr h.up)
  have hn := neg_neg_of_pos (inv_pos.mpr (sub_pos.mpr h.down))
  rcases hs with rfl|rfl|rfl
  · refine ⟨0,_,?_,?_,hp.ne'⟩
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (h.lower (le_of_lt hx)).2.symm
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h.up)] with x hl hr
      exact (h.rising hl (le_of_lt hr)).2.symm
  · refine ⟨_,_,?_,?_,(hn.trans hp).ne⟩
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h.up)] with x hr hl
      exact (h.rising hl (le_of_lt hr)).2.symm
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h.down)] with x hl hr
      exact (h.falling hl (le_of_lt hr)).2.symm
  · refine ⟨_,0,?_,?_,hn.ne'⟩
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h.down)] with x hr hl
      exact (h.falling hl (le_of_lt hr)).2.symm
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (h.upper hx).2.symm

/-- A continuous vector term drops out of the jump of a nonzero
multiple of the slope in a fixed nonzero direction. -/
theorem tangential (hs : h.knot s) {g : ℝ → Plane} (hg : Continuous g)
    (hc : c ≠ 0) (hx : x ≠ 0) :
    Tangential (fun t => (c*h.slope t) • x+g t) s x := by
  obtain ⟨l,r,hl,hr,he⟩ := h.sides hs
  have h₁ : Tendsto g (𝓝[<] s) (𝓝 (g s)) := (hg.tendsto _).mono_left nhdsWithin_le_nhds
  have h₂ : Tendsto g (𝓝[>] s) (𝓝 (g s)) := (hg.tendsto _).mono_left nhdsWithin_le_nhds
  refine ⟨_,_,((hl.const_mul c).smul tendsto_const_nhds).add h₁,
    ((hr.const_mul c).smul tendsto_const_nhds).add h₂,?_,c*(r-l),?_⟩
  · intro h'
    have hz := sub_eq_zero.mpr (add_right_cancel h')
    rw [← sub_smul,← mul_sub] at hz
    exact smul_ne_zero (mul_ne_zero hc (sub_ne_zero.mpr he)) hx hz
  · rw [add_sub_add_right_eq_sub,← sub_smul,mul_sub]

end Hat

end CNSAV.Experiment
