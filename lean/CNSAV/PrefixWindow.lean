import CNSAV.CommonThreshold
import CNSAV.WindowAccuracy

/-! Uniform initial estimates on arbitrary prefixes of a graded temporal mesh.
The numerical history and the reference mean use the same prescribed accuracy.
The endpoint bound is independent of that accuracy. -/

namespace CNSAV.Paper
open DiscreteInitial Partition Set

variable {N : ℕ} {t : ℕ → ℝ} {τ α G T d K R p ε : ℝ}

/-- A time reserved for the requested prefix. Dividing the comparison
time by the uniform node ratio includes the second Euler step in the
comparison even when only the first endpoint is in the prefix. -/
noncomputable def prefixTime (g : Grid N t τ α) (d γ K R p ε : ℝ) (m : ℝ → ℝ) :=
  proofTime g d γ K R p (prefixAccuracy ε) m/g.nodeRatio

/-- The upper bound on the early high energy after removing the
accuracy constraint from the absorption threshold. -/
noncomputable def prefixLimit (g : Grid N t τ α) (K R p : ℝ) :=
  (localGain g/(2*localCost g K R p)/oldCost g K R p)^p

/-- Common bound on the largest weighted high energy plus the entire
nodal gradient sum, depending only on grading, order and data bounds. -/
noncomputable def prefixCap (g : Grid N t τ α) (K R p : ℝ) :=
  let D := prefixLimit g K R p
  1+|D|+|earlyCap g K R p D|

private theorem time_bounds (g : Grid N t τ α) (m : ℝ → ℝ)
    (hK : 1 ≤ K) (hR : 0 ≤ R) (hp : 1 < p) (hε : 0 < ε) (hd : 0 < d) (γ : ℝ) :
    prefixTime g d γ K R p ε m ∈ Ioo 0 (d/2) := by
  obtain ⟨hb,hbd,_⟩ := choose_window g m hK hR hp (accuracy_bounds hε).1 hd γ
  exact ⟨div_pos hb (zero_lt_one.trans_le g.nodeRatio_pos),
    (div_le_self hb.le g.nodeRatio_pos).trans_lt hbd⟩

/-- For fixed physical and grading parameters, choose a time for each
positive accuracy and one energy bound for all accuracies. The formulas
agree on every original partition after a common enlargement of the
grading constant. Neither choice restricts the actual maximum step. -/
theorem common_window (ht : 0 < T) (lo : (3:ℝ)/4 < α) (hi : α < 1)
    (G : ℝ) (hd : 0 < d) (hK : 1 ≤ K) (hR : 0 ≤ R) (hp : 1 < p) (m : ℝ → ℝ) :
    ∃ (b : ℝ → ℝ) (C : ℝ), (0 < C ∧ ∀ ε, 0 < ε → b ε ∈ Ioo 0 (d/2)) ∧
      ∀ {N t τ} (q : Partition N t τ α G T),
        let g := (q.enlarge (le_max_left G 2)).grading.grid
        (∀ ε, b ε=prefixTime g d (1/T) K R p ε m) ∧ C=prefixCap g K R p := by
  obtain ⟨s,_⟩ := Schedule.refining ht lo hi
  let a := (s 0).grid.enlarge (le_max_right G 2)
  let g := a.grading.grid
  refine ⟨fun ε => prefixTime g d (1/T) K R p ε m,prefixCap g K R p,
    ⟨?_,fun _ hε => time_bounds g m hK hR hp hε hd _⟩,?_⟩
  · dsimp only [prefixCap]
    positivity
  intro N t τ q
  let c := q.enlarge (le_max_left G 2)
  refine ⟨?_,rfl⟩
  intro ε
  change prefixTime a.grading.grid d (1/T) K R p ε m =
    prefixTime c.grading.grid d (1/T) K R p ε m
  simp only [prefixTime,proofTime,windowCost,comparisonCost,a.final,c.final]
  rfl

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
    {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {Z : Seminorm ℝ V}
    {L D : V →ₗ[ℝ] V} {u₀ : V} {u : ℝ → V} {U P : ℕ → V} {S : ℕ → ℝ}

/-- The weighted maximum and complete Dirichlet sum for a prefix
through node j, the initial smallness of the two starts and subsequent
high energies, and the strong bounds on histories and integral means. The endpoint j may be one, with no upper bound on later steps. -/
theorem Partition.prefix_estimates (q : Partition N t τ α G T)
    (hd : 0 < d) (hε : 0 < ε) (m : ℝ → ℝ) (sp : Fractional J B Z L D p K)
    (init : ‖u₀‖^2 ≤ R) (approx : Approximable J B Z L u₀ m)
    (f : Flow J B u₀ u)
    (sol : WeightedTrajectory (N+2) (cutoff N t d) t 1 (1/T) u₀ J B U P S)
    (j : ℕ) (lo : 1 ≤ j) (hi : j ≤ N+2) :
    let g := q.grading.grid
    t j ≤ prefixTime g d (1/T) K R p ε m →
    ((Finset.range j).sup' ⟨0,Finset.mem_range.mpr lo⟩
      (fun n => highEnergy L p (cutoff N t d) t U (n+1)))+
      (∑ n ∈ Finset.range j, k t (n+1)*‖J.symm (U (n+1))‖^2) ≤ prefixCap g K R p ∧
    (∀ n, 1 ≤ n → n < j → Real.sqrt (t (n+1))*Z (history t U n) ≤ ε) ∧
    (∀ n, 2 ≤ n → n < j →
      Real.sqrt (t (n+1))*(Z (history t U n)+Z (meanAt t u n)) ≤ ε) ∧
    (∀ i, 1 ≤ i → i ≤ j → highEnergy L p (cutoff N t d) t U i ≤ ε) ∧
    ‖U j-u₀‖ ≤ ε ∧
    (∑ n ∈ Finset.range j, stageCost J (cutoff N t d) t U n) ≤ ε := by
  intro g hj
  let η := prefixAccuracy ε
  let b := proofTime g d (1/T) K R p η m
  let δ := localLimit g K R p η
  let A := prefixLimit g K R p
  have hR := (sq_nonneg _).trans init
  obtain ⟨hη,h₁,h₃⟩ := accuracy_bounds hε
  obtain ⟨hb,hbd,win⟩ := choose_window g m sp.one hR sp.lower hη hd (1/T)
  obtain ⟨hr,hδ₀⟩ := win.small_budget sp.one hR sp.lower h₁
  obtain ⟨z,hz⟩ := approx _ win.pos
  have hratio := zero_lt_one.trans_le g.nodeRatio_pos
  have htime : t j ≤ b := hj.trans (div_le_self hb.le g.nodeRatio_pos)
  have ht₂ : t 2 ≤ b := by
    have ht := (g.adjacentNodes 0 q.regular).2
    apply (q.inc 2 (by have := q.regular; omega)).le.trans (ht.trans _)
    exact (mul_le_mul_of_nonneg_left (nodes_mono q.inc lo hi) hratio.le).trans
      ((le_div_iff₀' hratio).mp hj)
  have ht : t (max 2 j) ≤ b := by
    rcases le_total 2 j with h|h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  have before : max 2 j ≤ cutoff N t d := by
    apply Finset.le_max'
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),ht.trans (hbd.trans (half_lt_self hd)).le⟩)
  have e := win.early sol init q.damping.1.le q.damping.2.le hz sp q.regular
    (le_max_left 2 j) before ht
  have hj' := le_max_right 2 j
  have ha : η ≤ ε := by unfold η; linarith only [hη,h₃]
  refine ⟨?_,fun n hn hn' => (e.history n hn (hn'.trans_le hj')).trans ha,?_,
    fun i hi hi' => (e.high i hi (hi'.trans hj')).trans (hδ₀.trans ha),?_⟩
  · obtain ⟨ho,hc,hg,hs,_⟩ := g.local_constants sp.one hR (p := p)
    have hδ : δ ≤ A := by
      unfold δ A localLimit localTolerance prefixLimit
      exact Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_right (min_le_right _ _) ho.le) (zero_lt_one.trans sp.lower).le
    have hhigh := Finset.sup'_le (show (Finset.range j).Nonempty from ⟨0,Finset.mem_range.mpr lo⟩)
      (fun n => highEnergy L p (cutoff N t d) t U (n+1))
      (fun n hn => e.high (n+1) (by omega) ((Finset.mem_range.mp hn).trans_le hj'))
    have hE := regularity_nonneg sol L p (zero_le_one.trans hs) hi
    have hsum := (le_add_of_nonneg_left hE).trans (e.nodal sol init q.damping.1.le sp lo hj').1
    have hjump : 0 ≤ jumpCost g K p := by unfold jumpCost; positivity
    have hcap : earlyCap g K R p δ ≤ earlyCap g K R p A :=
      add_le_add (add_le_add (add_le_add hδ le_rfl) le_rfl) (mul_le_mul_of_nonneg_left hδ hjump)
    exact add_le_add ((hhigh.trans hδ).trans ((le_abs_self A).trans
      (le_add_of_nonneg_left zero_le_one))) ((hsum.trans hcap).trans (le_abs_self _))
  · intro n hn hn'
    have hy := e.history n (by omega) (hn'.trans_le hj')
    have hm := win.mean hz sp.toVelocityEstimates f init q.zero q.inc hn (hn'.trans_le hi)
      ((nodes_mono q.inc hn' hi).trans htime)
    rw [mul_add]
    exact (add_le_add hy hm).trans (by linarith only [hη,h₃])
  · obtain ⟨hm,hq⟩ := win.numerical sol init q.damping.1.le q.damping.2.le hz
      (hj'.trans before) htime
    constructor
    · apply (norm_sub_le_norm_sub_add_norm_sub (U j) z u₀).trans
      rw [norm_sub_rev z]
      linarith only [hm,hz.approx,hr,h₃]
    · have hρ := win.pos
      exact hq.trans ((show _^2 ≤ _ from by
        rw [sq]; exact mul_le_of_le_one_right hρ.le win.one).trans (hr.trans ha))

end CNSAV.Paper
