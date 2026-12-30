import CNSAV.EventuallyBoundedIntegral

/-! A nonnegative integral majorized point by point by terms of a series of uniformly bounded total mass. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} {F : ℕ → X → ℝ} {C : ℝ}

/-- A covering bound for ordinary integrals. Existence of one
dominating term at every point suffices. The partial sums need
only have uniformly bounded integrals. -/
theorem integral_by_cover (hc : 0 ≤ C)
    (hm : AEStronglyMeasurable f μ) (hp : ∀ x, 0 ≤ f x)
    (hi : ∀ n, Integrable (F n) μ) (hn : ∀ n x, 0 ≤ F n x)
    (hb : ∀ n, (∑ i ∈ Finset.range n, ∫ x, F i x ∂μ) ≤ C)
    (he : ∀ x, ∃ j, f x ≤ F j x) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ C := by
  let V := fun n x => ∑ i ∈ Finset.range n, F i x
  have ih (n) : Integrable (V n) μ := integrable_finset_sum _ fun i _ => hi i
  apply eventual_integral_bound hc hm hp ih (fun _ x => Finset.sum_nonneg fun i _ => hn i x)
  · intro n
    unfold V
    rw [integral_finset_sum _ (fun i _ => hi i)]
    exact hb n
  filter_upwards with x
  obtain ⟨j,hj⟩ := he x
  have h : ∀ᶠ n in atTop, ENNReal.ofReal (f x) ≤ ENNReal.ofReal (V n x) := by
    filter_upwards [eventually_gt_atTop j] with n h
    exact ENNReal.ofReal_le_ofReal (hj.trans (Finset.single_le_sum
      (f := fun i => F i x) (fun i _ => hn i x) (Finset.mem_range.mpr h)))
  exact le_liminf_of_le (by isBoundedDefault) h

end CNSAV.Domain
