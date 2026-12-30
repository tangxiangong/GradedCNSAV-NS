import CNSAV.RefiningTime
import CNSAV.History

/-! Two interior crossing indices and uniform control of
the actual unequal-step history over the intervening span. -/

namespace CNSAV.Paper
open Set Filter
open scoped Topology RealInnerProductSpace
variable {T α A : ℝ} {m n : ℕ}
namespace Schedule

variable (g : Schedule T α A) {δ : ℝ}

/-- A time span contained in [δ/4,δ] with length at least δ/4.
The older history node at the left endpoint also lies inside. -/
structure Span (g : Schedule T α A) (δ : ℝ) (i j : ℕ) : Prop where
  /-- Both starts precede the span. -/
  left : 2 ≤ i
  /-- A genuine span of steps. -/
  order : i < j
  /-- The right index is computed. -/
  right : j ≤ g.N+2
  /-- The previous history time is separated from zero. -/
  previous : δ/4 ≤ g.t (i-1)
  /-- Right endpoint has not crossed δ. -/
  stop : g.t j ≤ δ
  /-- Positive lower bound on length. -/
  length : δ/4 ≤ g.t j-g.t i

/-- The two actual cutoffs at δ/2 and δ supply the span. -/
theorem span (hd : 0 < δ) (hd' : δ < T) (fine : g.size ≤ δ/8) :
    ∃ i j, Span g δ i j := by
  let i := Partition.cutoff g.N g.t (δ/2)
  let j := Partition.cutoff g.N g.t δ
  obtain ⟨hl,hi,hp,ht,_⟩ := g.grid.crossing (show δ/2 < T by linarith)
    (show g.size ≤ δ/2/4 by linarith only [fine])
  obtain ⟨_,hj,_,hu,hv⟩ := g.grid.crossing hd' (show g.size ≤ δ/4 by linarith)
  have hm : g.t i < g.t j := by
    change g.t i ≤ δ/2 at ht
    change δ < g.t (j+1) at hv
    linarith only [ht,hv,g.step hj,hd,fine]
  have hij : i < j := lt_of_not_ge (fun h => hm.not_ge (nodes_mono g.grid.inc h hi.le))
  refine ⟨i,j,hl,hij,hj.le,?_,hu,?_⟩
  · change δ/2/2 < g.t (i-1) at hp
    linarith only [hp]
  · change g.t i ≤ δ/2 at ht
    change δ < g.t (j+1) at hv
    linarith only [ht,hv,g.step hj,hd,fine]

variable {g} {i j : ℕ}

/-- Every node in the span or its previous history belongs to
the same compact interval. -/
theorem Span.node (h : Span g δ i j) (hl : i-1 ≤ n) (hr : n ≤ j) :
    g.t n ∈ Icc (δ/4) δ :=
  ⟨h.previous.trans (nodes_mono g.grid.inc hl (hr.trans h.right)),
    (nodes_mono g.grid.inc hr h.right).trans h.stop⟩

/-- A history multiplier determined just by the grading constants. -/
noncomputable def multiplier (T α A : ℝ) :=
  let G := Partition.normalize A T α
  1+(Grading.factor G α)^2*((Grading.ratio G)^2)^α

/-- The uniform history multiplier is at least one. -/
theorem one_multiplier (T α A : ℝ) : 1 ≤ multiplier T α A :=
  le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (sq_nonneg _) _))

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {U : ℕ → V} {x : V} {ρ : ℝ}

/-- The history coefficients sum to one, so the original
seminorm estimate applies to deviations from any fixed velocity. -/
theorem history_near (g : Schedule T α A) (lo : 2 ≤ n) (hi : n < g.N+2)
    (hv : ‖U n-x‖ ≤ ρ) (hw : ‖U (n-1)-x‖ ≤ ρ) :
    ‖history g.t U n-x‖ ≤ multiplier T α A*(ρ+ρ) := by
  have hc : history g.t (fun _ => x) n=x := by
    rw [history,if_neg (not_lt.mpr lo)]
    module
  have he := history_sub g.t U (fun _ => x) n
  rw [hc] at he
  rw [he]
  exact (g.grid.grading.grid.history_le g.grid.zero g.grid.inc lo hi
    (normSeminorm ℝ V) _).trans
      (mul_le_mul_of_nonneg_left (add_le_add hv hw) (zero_le_one.trans (one_multiplier T α A)))

/-- The arithmetic velocity mean does not enlarge a mass ball. -/
theorem average_near (lo : 2 ≤ n) (hv : ‖U n-x‖ ≤ ρ) (hw : ‖U (n+1)-x‖ ≤ ρ) :
    ‖stage (savWeight n) (U (n+1)) (U n)-x‖ ≤ ρ := by
  rw [show stage (savWeight n) (U (n+1)) (U n)-x=
      ((1:ℝ)/2) • (U (n+1)-x)+((1:ℝ)/2) • (U n-x) by
    rw [stage,savWeight,if_neg (not_lt.mpr lo)]; module]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : 0 < (1:ℝ)/2)]
  linarith only [hv,hw]

end Schedule

end CNSAV.Paper
