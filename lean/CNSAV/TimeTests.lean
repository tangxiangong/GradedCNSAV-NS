import CNSAV.EnergyProduct

/-! Smooth scalar tests supported strictly inside the observation interval and their zero-integral primitives. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open scoped Interval
namespace Temporal
variable {T t a b c : ℝ} {f g φ ψ d : ℝ → ℝ}

/-- A scalar time test vanishes in neighborhoods of both endpoints. -/
def Test (T : ℝ) (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ioo 0 T

/-- An interior time test vanishes off the open interval. -/
theorem Test.zero (h : Test T φ) (ht : t ∉ Ioo 0 T) : φ t=0 := by
  by_contra hn
  exact ht (h.2.2 (subset_tsupport φ hn))

/-- Compact time tests may be integrated over the whole real line. -/
theorem Test.restrict (h : Test T φ) (g : ℝ → ℝ) :
    (∫ s in Ioc 0 T, φ s*g s)=∫ s, φ s*g s :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => by
    rw [h.zero (mt (@Ioo_subset_Ioc_self ℝ _ 0 T s) hs),zero_mul]

/-- The space of time tests is closed under subtracting any scalar
multiple of another test. -/
theorem Test.combine (h : Test T φ) (k : Test T ψ) (c : ℝ) :
    Test T (fun s => φ s-c*ψ s) := by
  have hK := h.2.1.isCompact.union k.2.1.isCompact
  have hi : Function.support (fun s => φ s-c*ψ s) ⊆ tsupport φ ∪ tsupport ψ := by
    intro t ht
    by_contra he
    rw [mem_union,not_or] at he
    have he₁ : φ t=0 := Classical.byContradiction fun hu => he.1 (subset_tsupport φ hu)
    have he₂ : ψ t=0 := Classical.byContradiction fun hu => he.2 (subset_tsupport ψ hu)
    exact ht (by simp only [he₁,he₂,mul_zero,sub_zero])
  exact ⟨h.1.sub (contDiff_const.mul k.1),HasCompactSupport.of_support_subset_isCompact hK hi,
    (closure_minimal hi hK.isClosed).trans (union_subset h.2.2 k.2.2)⟩

/-- The derivative of the indefinite integral is the prescribed
smooth function at every real argument. -/
theorem smooth_integral (h : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (fun t => ∫ s in (0:ℝ)..t, ψ s) ∧
      deriv (fun t => ∫ s in (0:ℝ)..t, ψ s)=ψ := by
  have hd (t : ℝ) : HasDerivAt (fun t => ∫ s in (0:ℝ)..t, ψ s) (ψ t) t :=
    intervalIntegral.integral_hasDerivAt_right (h.continuous.intervalIntegrable 0 t)
      h.continuous.stronglyMeasurable.stronglyMeasurableAtFilter h.continuous.continuousAt
  have he := funext fun t => (hd t).deriv
  exact ⟨contDiff_infty_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt,he.symm ▸ h⟩,he⟩


/-- Each compactly supported interior test of zero mean is the
derivative of an interior test with the same temporal support bounds. -/
theorem Test.primitive (ht : 0 < T) (h : Test T ψ) (hi : (∫ s, ψ s)=0) :
    ∃ φ, Test T φ ∧ deriv φ=ψ := by
  obtain ⟨c,hc⟩ := nonempty_Ioo.mpr ht
  let K := insert c (tsupport ψ)
  have hk : IsCompact K := h.2.1.isCompact.insert c
  have hs : K ⊆ Ioo 0 T := insert_subset hc h.2.2
  obtain ⟨a,ha,hl⟩ := hk.exists_isMinOn (insert_nonempty _ _) continuous_id.continuousOn
  obtain ⟨b,hb,hu⟩ := hk.exists_isMaxOn (insert_nonempty _ _) continuous_id.continuousOn
  have h₁ := (hs ha).1
  have h₂ := (hs hb).2
  have he (s : ℝ) (hn : ψ s ≠ 0) : s ∈ Icc a b := by
    have hh : s ∈ K := mem_insert_of_mem _ (subset_tsupport ψ hn)
    exact ⟨hl hh,hu hh⟩
  have hj : Function.support (fun t => ∫ s in (0:ℝ)..t, ψ s) ⊆ Icc a b := by
    intro t hn
    constructor
    · by_contra! hx
      apply hn
      exact intervalIntegral.integral_zero_ae (Eventually.of_forall fun s h' =>
        Classical.byContradiction fun hn' =>
          (max_lt h₁ hx).not_ge ((he s hn').1.trans h'.2))
    · by_contra! hx
      apply hn
      have h₀ : 0 < t := (hs hb).1.trans hx
      change (∫ s in (0:ℝ)..t, ψ s)=0
      rw [intervalIntegral.integral_of_le h₀.le]
      refine Eq.trans ?_ hi
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      exact fun s h' => Classical.byContradiction fun hn' =>
        h' ⟨h₁.trans_le (he s hn').1,(he s hn').2.trans hx.le⟩
  obtain ⟨hc',hd⟩ := smooth_integral h.1
  refine ⟨_,⟨hc',HasCompactSupport.of_support_subset_isCompact isCompact_Icc hj,?_⟩,hd⟩
  exact (closure_minimal hj isClosed_Icc).trans fun _ hw =>
    ⟨h₁.trans_le hw.1,hw.2.trans_lt h₂⟩

end Temporal

end CNSAV.Domain
