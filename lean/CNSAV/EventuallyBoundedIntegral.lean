import CNSAV.StripEnergy

/-! A nonnegative integral estimate from pointwise eventual majorants with uniformly bounded integrals. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {F : ℕ → X → ℝ}
    {f : X → ℝ} {C : ℝ}

/-- Fatou's lemma allows the majorant to depend on the index.
There need not be a common pointwise majorant known to be integrable. -/
theorem eventual_integral_bound (hc : 0 ≤ C)
    (hm : AEStronglyMeasurable f μ) (hp : ∀ x, 0 ≤ f x)
    (hi : ∀ n, Integrable (F n) μ) (hn : ∀ n x, 0 ≤ F n x)
    (hb : ∀ n, (∫ x, F n x ∂μ) ≤ C)
    (he : ∀ᵐ x ∂μ, ENNReal.ofReal (f x) ≤
      liminf (fun n => ENNReal.ofReal (F n x)) atTop) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ C := by
  have hu : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal C := by
    refine (lintegral_mono_ae he).trans ((lintegral_liminf_le'
      (f := fun n x => ENNReal.ofReal (F n x))
      (fun n => (hi n).1.aemeasurable.ennreal_ofReal)).trans ?_)
    refine liminf_le_of_le (by isBoundedDefault) ?_
    intro b h
    obtain ⟨n,hh⟩ := h.exists
    refine hh.trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (Eventually.of_forall (hn n))]
    exact ENNReal.ofReal_le_ofReal (hb n)
  exact ⟨⟨hm,(hasFiniteIntegral_iff_ofReal (Eventually.of_forall hp)).mpr
    (hu.trans_lt ENNReal.ofReal_lt_top)⟩,by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hp) hm]
    exact ENNReal.toReal_le_of_le_ofReal hc hu⟩

end CNSAV.Domain
