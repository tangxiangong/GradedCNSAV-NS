import CNSAV.CoreContinuity
import CNSAV.ClosedMultiplier

/-! Strong graph closure preserves both inequalities and defines a single-valued operator in the intrinsic H^r domain. -/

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

/-- The completed potential on H^r is linear under subtraction,
by synchronizing the two independent smooth approximations. -/
theorem Lifts.sub (h : Lifts r v₁ w₁) (h' : Lifts r v₂ w₂)
    (hs : planeSmooth ≤ (wholeLow r).space) (hr : r/2 ≤ 1) :
    Lifts r (v₁-v₂) (w₁-w₂) := by
  obtain ⟨hv,f,g,hf,ht,hu⟩ := h
  obtain ⟨hw,f',g',hf',ht',hu'⟩ := h'
  exact ⟨(wholeLow r).space.sub_mem hv hw,fun n => f n-f' n,fun n => g n-g' n,
    fun n => (hf n).sub (hf' n) hr,
    ClassNorm.diff_limit hv hw (fun n => hs (hf n).1) (fun n => hs (hf' n).1) ht ht',
    hu.sub hu'⟩

/-- The full H^r norm is equivalent to the L² norm of the extended
potential with the same two constants as on the smooth core. -/
theorem Lifts.equivalence (h : Lifts r v w) (p : SmoothPotential r C)
    (hs : planeSmooth ≤ (wholeLow r).space) :
    (wholeLow r).size v ≤ C*‖w‖ ∧ ‖w‖ ≤ C*(wholeLow r).size v := by
  obtain ⟨hv,f,g,hf,ht,hu⟩ := h
  have h₁ := ClassNorm.size_limit hv (fun n => hs (hf n).1) ht
  have h₂ := hu.norm
  constructor
  · exact le_of_tendsto_of_tendsto' h₁ (h₂.const_mul C) (fun n => by
      simpa only [(hf n).mass] using (p.equivalence _ (hf n).1).2.1)
  exact le_of_tendsto_of_tendsto' h₂ (h₁.const_mul C) (fun n => by
    simpa only [(hf n).mass] using (p.equivalence _ (hf n).1).2.2)

/-- Uniqueness of the extended L² output at every point in the
intrinsic domain, independently of the approximating sequences. -/
theorem Lifts.unique (h : Lifts r v w₁) (h' : Lifts r v w₂)
    (p : SmoothPotential r C) (hs : planeSmooth ≤ (wholeLow r).space)
    (hr : r/2 ≤ 1) : w₁=w₂ := by
  have he := ((h.sub h' hs hr).equivalence p hs).2
  rw [sub_self,ClassNorm.zero,mul_zero] at he
  exact sub_eq_zero.mp (norm_le_zero_iff.mp he)

end Potential

end CNSAV.Domain
