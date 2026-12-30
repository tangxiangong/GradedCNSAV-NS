import CNSAV.SmoothPiece
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Open-set weak derivatives and uniqueness of the operator-valued distribution. -/

namespace CNSAV.FEM
open Set MeasureTheory Filter Metric
open scoped ContDiff ENNReal Topology RealInnerProductSpace

variable {Ω : Polygon} {n k : ℕ} {h A : ℝ} {mesh : Triangulation Ω n h A}
    {T : Triangle}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Plane → E} {g : Plane → Plane →L[ℝ] E} {φ : Plane → ℝ}
variable {O : Set Plane} {d : Plane → Plane →L[ℝ] E}

/-- Compact support permits weak differentiation using full-plane
integrals. No condition is imposed on either representative outside O. -/
theorem weak_iff : WeakDerivative O f g ↔
    ∀ φ, TestOn O φ → ∀ v, (∫ x, φ x • g x v)= -(∫ x, fderiv ℝ φ x v • f x) := by
  have hl (φ) (ht : TestOn O φ) (v : Plane) : (∫ x in O, φ x • g x v)=∫ x, φ x • g x v := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hz : φ x=0 := by
      by_contra hn
      exact hx (ht.2.2 (subset_closure hn))
    rw [hz,zero_smul]
  have hr (φ) (ht : TestOn O φ) (v : Plane) :
      (∫ x in O, fderiv ℝ φ x v • f x)=∫ x, fderiv ℝ φ x v • f x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hz : fderiv ℝ φ x=0 := by
      by_contra hn
      exact hx (ht.2.2 (support_fderiv_subset ℝ hn))
    rw [hz,ContinuousLinearMap.zero_apply,zero_smul]
  constructor
  · intro h φ ht v
    rw [← hl _ ht,← hr _ ht]
    exact h _ ht v
  · intro h φ ht v
    rw [hl _ ht,hr _ ht]
    exact h _ ht v

/-- Weak derivatives restrict to any smaller open set. -/
theorem WeakDerivative.restrict {U : Set Plane} (a : WeakDerivative O f g) (hu : U ⊆ O) :
    WeakDerivative U f g :=
  weak_iff.mpr fun φ ht => weak_iff.mp a φ ⟨ht.1,ht.2.1,ht.2.2.trans hu⟩

/-- Uniqueness almost everywhere of the full matrix of a weak
derivative. The distributional fundamental lemma applies to the
operator-valued difference, so no countable choice of directions is needed. -/
theorem WeakDerivative.unique [CompleteSpace E] (a : WeakDerivative O f g)
    (b : WeakDerivative O f d) (ho : IsOpen O) (hg : Integrable g) (hd : Integrable d) :
    g =ᵐ[volume.restrict O] d := by
  have he := ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((hg.sub hd).locallyIntegrable.locallyIntegrableOn O) (by
      intro φ hp hc hi
      have ht : TestOn O φ := ⟨hp,hc,hi⟩
      have h₁ := hg.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hp.continuous hc
      have h₂ := hd.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hp.continuous hc
      simp only [Pi.sub_apply,smul_sub]
      rw [integral_sub h₁ h₂,sub_eq_zero]
      apply ContinuousLinearMap.ext
      intro v
      rw [ContinuousLinearMap.integral_apply h₁,ContinuousLinearMap.integral_apply h₂]
      simp only [ContinuousLinearMap.smul_apply,weak_iff.mp a φ ht,weak_iff.mp b φ ht])
  exact (ae_restrict_iff' ho.measurableSet).mpr
    (he.mono fun x hx h => sub_eq_zero.mp (hx h))

end CNSAV.FEM
