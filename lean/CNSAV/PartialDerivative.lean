import CNSAV.Polynomials
import CNSAV.ReferenceElement
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! The derivative on a polynomial element agrees almost everywhere
with the local weak derivative. Both integration by parts and the
fundamental lemma for distributions are taken from mathlib. -/

namespace CNSAV.FEM
open Set MeasureTheory Filter
open scoped ContDiff

variable {Ω : Polygon} {n k l : ℕ} {h A : ℝ} {mesh : Triangulation Ω n h A}
    {T : Triangle} {f g : Plane → ℝ} {u v : Plane → Plane}

/-- The two coordinate directions. -/
noncomputable def axis (j : Fin 2) : Plane := EuclideanSpace.single j 1

/-- Distributional differentiation on an open set with compact tests.
Representatives outside that set do not enter either integral. -/
def Partial (O : Set Plane) (v : Plane) (f g : Plane → ℝ) :=
  ∀ φ, TestOn O φ → (∫ x, φ x*g x)= -(∫ x, (fderiv ℝ φ x v)*f x)

/-- Every smooth function has its classical derivative as a weak
derivative on any open subset. -/
theorem classical_partial {O : Set Plane} (hf : ContDiff ℝ ∞ f) (v : Plane) :
    Partial O v f (fun x => fderiv ℝ f x v) := by
  rintro φ ⟨hp,hc,_⟩
  have h₁ := (hf.continuous_fderiv (by simp)).clm_apply (continuous_const (y := v))
  have h₂ := (hp.continuous_fderiv (by simp)).clm_apply (continuous_const (y := v))
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((h₂.mul hf.continuous).integrable_of_hasCompactSupport ((hc.fderiv_apply ℝ v).mul_right))
    ((hp.continuous.mul h₁).integrable_of_hasCompactSupport hc.mul_right)
    ((hp.continuous.mul hf.continuous).integrable_of_hasCompactSupport hc.mul_right)
    (hp.differentiable (by simp)) (hf.differentiable (by simp))

/-- Locality of distributional derivatives where the field agrees
almost everywhere with a smooth function. -/
theorem Partial.local_eq {O U : Set Plane} {v : Plane} {p : Plane → ℝ}
    (hg : Partial O v f g) (hi : Integrable g)
    (ho : IsOpen U) (hu : U ⊆ O) (hp : ContDiff ℝ ∞ p)
    (he : f =ᵐ[volume.restrict U] p) :
    g =ᵐ[volume.restrict U] (fun x => fderiv ℝ p x v) := by
  let q := fun x => fderiv ℝ p x v
  have hq : Continuous q := (hp.continuous_fderiv (by simp)).clm_apply continuous_const
  have h₁ : LocallyIntegrableOn (fun x => g x-q x) U volume :=
    (hi.locallyIntegrable.sub hq.locallyIntegrable).locallyIntegrableOn U
  have hz := ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero h₁ (by
    intro φ hφ hc ht
    have h₂ := hg φ ⟨hφ,hc,ht.trans hu⟩
    have h₃ := classical_partial (O := U) hp v φ ⟨hφ,hc,ht⟩
    have he' : (fun x => fderiv ℝ φ x v*f x) =ᵐ[volume] (fun x => fderiv ℝ φ x v*p x) := by
      filter_upwards [(ae_restrict_iff' ho.measurableSet).mp he] with x hx
      by_cases h : x ∈ U
      · rw [hx h]
      · have h' : fderiv ℝ φ x=0 := by
          by_contra hne
          exact h (ht (support_fderiv_subset ℝ hne))
        simp [h']
    have hi₁ := hi.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hφ.continuous hc
    have hi₂ : Integrable (fun x => φ x • q x) := hq.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hφ.continuous hc
    simp only [smul_eq_mul,mul_sub] at hi₁ hi₂ ⊢
    rw [integral_sub hi₁ hi₂,h₂,integral_congr_ae he',show (∫ x, φ x*q x)=_ from h₃,sub_self])
  exact (ae_restrict_iff' ho.measurableSet).mpr
    (hz.mono fun _ h hx => sub_eq_zero.mp (h hx))

/-- A coordinate derivative of a weak field on a polynomial cell is
again polynomial there. -/
theorem Partial.polynomial {O : Set Plane} {v : Plane}
    (hg : Partial O v f g) (hi : Integrable g) (hu : interior T.cell ⊆ O)
    (hf : LocalPoly T k f) : LocalPoly T k g := by
  obtain ⟨p,hp,he⟩ := hf
  exact ⟨_,hp.derivative v,hg.local_eq hi isOpen_interior hu hp.smooth he⟩

end CNSAV.FEM
