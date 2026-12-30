import CNSAV.LiftEquivalence
import CNSAV.PotentialFatou
import CNSAV.CompactApproximation
import CNSAV.FirstLow

/-! The Bessel potential of an arbitrary H¹ field belongs to the critical finite exponent, with the same constant as on compact smooth fields. -/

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

/-- H¹ approximation on the whole plane implies approximation
in H^r for every strictly lower positive order. -/
theorem low_errors (hr : r ∈ Ioo (0:ℝ) 1) (hv : v ∈ wholeFirst.space)
    (hf : ∀ n, F₁ n ∈ planeSmooth)
    (ht : Tendsto (fun n => wholeFirst.size (F₁ n-v)) atTop (𝓝 0)) :
    Tendsto (fun n => (wholeLow r).size (F₁ n-v)) atTop (𝓝 0) := by
  have hu := ht.const_mul (Upper.firstCost r)
  rw [mul_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun _ => (wholeLow r).nonneg _) (fun n => (Upper.first_low hr
      (wholeFirst.space.sub_mem (smooth_subset_first (hf n)) hv)).2)

/-- Each lifted smooth output belongs to the critical finite exponent
and satisfies the H¹ bound as an L² equivalence class. -/
theorem CorePair.finite (h : CorePair r v w) (p : SmoothPotential r C) :
    MemLp w (index r) volume ∧ planeLp r w ≤ C*wholeFirst.size v := by
  obtain ⟨hm,he⟩ := p.middle v h.1
  exact ⟨hm.ae_eq h.2.symm,(h.lp r).trans_le he⟩

/-- Extend the finite exponent estimate to every H¹ velocity.
The same sequence converges in H^r and the multiplier limit belongs
to L^(2/r) by lower semicontinuity. -/
theorem strong_lift (p : SmoothPotential r C) (hc : 0 ≤ C)
    (hr : r ∈ Ioo (0:ℝ) 1) (hv : v ∈ wholeFirst.space) :
    ∃ w, Lifts r v w ∧ MemLp w (index r) volume ∧ planeLp r w ≤ C*wholeFirst.size v := by
  obtain ⟨f,hf,ht⟩ := first_core v hv
  choose g hg using fun n => core_output p (hf n)
  have hs : planeSmooth ≤ (wholeLow r).space :=
    fun _ h => (Upper.first_low hr (smooth_subset_first h)).1
  have hx := (Upper.first_low hr hv).1
  have he := low_errors hr hv hf ht
  have ha : r/2 ≤ 1 := by linarith only [hr.2]
  obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete (cauchy_output p ha hc hs hx hg he)
  have hb := (ClassNorm.size_limit hv (fun n => smooth_subset_first (hf n)) ht).const_mul C
  exact ⟨w,⟨hx,f,g,hg,he,hw⟩,lp_limit (s := r) (fun n => ((hg n).finite p).1)
    (fun n => ((hg n).finite p).2) hw hb⟩

/-- Uniqueness identifies the finite-exponent limit with the
previously constructed Bessel multiplier on all of H^r. -/
theorem Lifts.middle (h : Lifts r v w) (p : SmoothPotential r C) (hc : 0 ≤ C)
    (hr : r ∈ Ioo (0:ℝ) 1) (hv : v ∈ wholeFirst.space) :
    MemLp w (index r) volume ∧ planeLp r w ≤ C*wholeFirst.size v := by
  obtain ⟨w',hw',he⟩ := strong_lift p hc hr hv
  have hs : planeSmooth ≤ (wholeLow r).space :=
    fun _ h => (Upper.first_low hr (smooth_subset_first h)).1
  exact (h.unique hw' p hs (by linarith only [hr.2])).symm ▸ he

end Potential

end CNSAV.Domain
