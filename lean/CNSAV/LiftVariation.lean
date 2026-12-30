import CNSAV.FirstMultiplier

/-! Quantitative convergence of the critical-exponent potential norms for all smooth approximations of an H¹ field. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
open scoped FourierTransform ComplexConjugate
namespace Potential
variable {x y z p t ξ : Plane} {a b c r s d A B C M : ℝ}
    {f g : SchwartzMap Plane ℂ} {φ ψ : Plane → ℝ} {v w : Whole Plane} {j : Fin 2}
variable {F H : Fin 2 → SchwartzMap Plane ℂ} {u : Plane → Plane} {i : Fin 2}
variable {v₁ v₂ w₁ w₂ : Whole Plane} {u₁ u₂ : Plane → Plane}
    {F₁ F₂ G₁ G₂ : ℕ → Whole Plane} {q : ℝ≥0∞}

/-- The L^(2/r) potential norm is continuous with respect to H¹.
Both sides are norms of the completed operator in this estimate. -/
theorem Lifts.variation (h₁ : Lifts r v₁ w₁) (h₂ : Lifts r v₂ w₂)
    (p : SmoothPotential r C) (hc : 0 ≤ C) (hr : r ∈ Ioo (0:ℝ) 1)
    (hv : v₁ ∈ wholeFirst.space) (hw : v₂ ∈ wholeFirst.space) :
    |planeLp r w₁-planeLp r w₂| ≤ C*wholeFirst.size (v₁-v₂) := by
  have hs : planeSmooth ≤ (wholeLow r).space :=
    fun _ h => (Upper.first_low hr (smooth_subset_first h)).1
  have ha : r/2 ≤ 1 := by linarith only [hr.2]
  have he := (h₁.sub h₂ hs ha).middle p hc hr (wholeFirst.space.sub_mem hv hw)
  have hf := (h₂.sub h₁ hs ha).middle p hc hr (wholeFirst.space.sub_mem hw hv)
  have eq := wholeFirst.neg _ (wholeFirst.space.sub_mem hv hw)
  rw [neg_sub] at eq
  refine abs_sub_le_iff.mpr ⟨?_,?_⟩
  · have hl := lp_diff hr.2.le (h₂.middle p hc hr hw).1 he.1
    linarith only [hl,he.2]
  have hl := lp_diff hr.2.le (h₁.middle p hc hr hv).1 hf.1
  linarith only [hl,hf.2,congrArg (C * ·) eq]

/-- Approximating a rough field by any compact smooth representative
controls the difference of the explicit Fourier norm and the limit norm. -/
theorem Lifts.core_variation (h : Lifts r v w) (p : SmoothPotential r C)
    (hc : 0 ≤ C) (hr : r ∈ Ioo (0:ℝ) 1) (hv : v ∈ wholeFirst.space)
    (hu : v₁ ∈ planeSmooth) :
    |(potentials r).potential r v₁-planeLp r w| ≤ C*wholeFirst.size (v₁-v) := by
  obtain ⟨w₁,h₁⟩ := core_output p hu
  have hs : planeSmooth ≤ (wholeLow r).space :=
    fun _ h => (Upper.first_low hr (smooth_subset_first h)).1
  rw [← h₁.lp]
  exact (h₁.lifts hs).variation h p hc hr (smooth_subset_first hu) hv

end Potential

end CNSAV.Domain
