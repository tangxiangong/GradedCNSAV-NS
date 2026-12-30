import CNSAV.TransportTest

/-! Zero extension on a single open cell and its weak affine pullback. -/

namespace CNSAV.FEM
open Set MeasureTheory Filter Metric
open scoped ContDiff ENNReal Topology RealInnerProductSpace

variable {Ω : Polygon} {n k : ℕ} {h A : ℝ} {mesh : Triangulation Ω n h A}
    {T : Triangle}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Plane → E} {g : Plane → Plane →L[ℝ] E} {φ : Plane → ℝ}
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

omit [SecondCountableTopology E] [BorelSpace E] in
/-- Both Sobolev data sets for an element follow from the single
physical weak derivative. The derivative on the boundary is unused. -/
theorem LocalH1.piece (a : LocalH1 (interior T.cell) f g) (hg : StronglyMeasurable g) :
    Piece T f g := by
  have hc : Continuous (fun L : Plane →L[ℝ] E => L.comp T.frame.toContinuousLinearMap) :=
    continuous_id.clm_comp continuous_const
  have h₁ : StronglyMeasurable (pullGradient T g) :=
    hc.comp_stronglyMeasurable (hg.comp_measurable T.change.continuous.measurable)
  refine ⟨a,⟨a.measurable.comp T.change.continuous.measurable,?_,?_,T.integrable a.mass,
    h₁.aestronglyMeasurable,?_,a.weak.pull⟩⟩
  · exact fun x hx => a.field _ (mt (T.map_inside x).mp hx)
  · intro x hx
    rw [pullGradient,a.gradient _ (mt (T.map_inside x).mp hx)]
    rfl
  · apply ((T.integrable a.energy).mul_const (‖T.frame.toContinuousLinearMap‖^2)).mono'
      (h₁.norm.pow 2).aestronglyMeasurable
    apply Eventually.of_forall
    intro x
    change ‖‖pullGradient T g x‖^2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    change _ ≤ ‖g (T.map x)‖^2*_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.opNorm_comp_le _ _) _

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- Integrability of the squared norm after extending by zero. -/
theorem cut_integrable {U : Set Plane} (hu : MeasurableSet U)
    (h : IntegrableOn (fun x => ‖f x‖^2) U) :
    Integrable (fun x => ‖U.indicator f x‖^2) := by
  have he : (fun x => ‖U.indicator f x‖^2)=U.indicator (fun x => ‖f x‖^2) := by
    funext x
    by_cases hx : x ∈ U <;> simp [hx]
  rw [he]
  exact h.integrable_indicator hu

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- Changing representatives on a null set of the open cell
preserves the distributional derivative there. -/
theorem WeakDerivative.congr {U : Set Plane} {p : Plane → E} {q : Plane → Plane →L[ℝ] E}
    (a : WeakDerivative U f g) (hf : f =ᵐ[volume.restrict U] p)
    (hg : g =ᵐ[volume.restrict U] q) : WeakDerivative U p q := by
  intro φ hφ v
  rw [integral_congr_ae (hg.symm.mono (fun x h => congrArg
    (fun A : Plane →L[ℝ] E => φ x • A v) h)),
    integral_congr_ae (hf.symm.mono (fun x h => congrArg
      (fun y => fderiv ℝ φ x v • y) h))]
  exact a _ hφ v

omit [SecondCountableTopology E] [BorelSpace E] in
/-- Cutting a field and its interior gradient to one open element
gives the two sets of weak data needed by the scaled difference estimate. -/
theorem cut_piece (hf : Measurable f) (hg : StronglyMeasurable g)
    (hm : IntegrableOn (fun x => ‖f x‖^2) (interior T.cell))
    (he : IntegrableOn (fun x => ‖g x‖^2) (interior T.cell))
    (hw : WeakDerivative (interior T.cell) f g) :
    Piece T ((interior T.cell).indicator f) ((interior T.cell).indicator g) := by
  have hu : MeasurableSet (interior T.cell) := isOpen_interior.measurableSet
  have h₁ := hg.indicator hu
  refine LocalH1.piece ⟨hf.indicator hu,fun _ h => indicator_of_notMem h _,
    fun _ h => indicator_of_notMem h _,cut_integrable hu hm,h₁.aestronglyMeasurable,
    cut_integrable hu he,hw.congr ?_ ?_⟩ h₁
  · filter_upwards [ae_restrict_mem hu] with x hx
    exact (indicator_of_mem hx _).symm
  · filter_upwards [ae_restrict_mem hu] with x hx
    exact (indicator_of_mem hx _).symm

end CNSAV.FEM
