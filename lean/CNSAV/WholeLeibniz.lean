import CNSAV.RoughColumn
import CNSAV.LeibnizStatement

/-! The rough product estimate with the actual Bessel multiplier and the full gradient tensor, followed by both critical embeddings. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ} {hs : strong Ω ≤ bounded Ω}
variable {x y z : Whole Plane} {G H : Whole Tensor} {φ : Plane → ℝ} {f : Plane → Plane}
open Potential
variable {B : Radii Ω}

/-- Assemble both Cartesian estimates and the single-valued graph.
The same estimate holds for all zero extensions and, more generally,
for every pair of admissible plane fields. -/
theorem whole_products (B : Radii Ω) (a : OrdinaryPlane r C) (p : SmoothPotential r C)
    (go : GrafakosOh r C) (hc : 1 ≤ C) (ha : planeCost C ≤ A)
    (hr : r ∈ Ioo (0:ℝ) (1/2)) : WholeProducts r A := by
  have h₀ := zero_le_one.trans hc
  have h := (planeCost_lower h₀).trans ha
  have hp := h₀.trans h
  have ht : r ∈ Ioo (0:ℝ) 1 := ⟨hr.1,by linarith only [hr.2]⟩
  have h₁ : r/2 ≤ 1 := by linarith only [ht.2]
  constructor
  · intro x hx
    obtain ⟨z,hz⟩ := exists_lift p h₁ h₀ a.smoothLow a.lowCore hx
    exact ⟨z,hz,fun _ hu => hu.unique hz p a.smoothLow h₁⟩
  · intro x z hz
    obtain ⟨h₂,h₃⟩ := hz.equivalence p a.smoothLow
    exact ⟨h₂.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _)),
      h₃.trans (mul_le_mul_of_nonneg_right h ((wholeLow r).nonneg _))⟩
  · intro x hx z hz
    obtain ⟨hm,he⟩ := hz.middle p h₀ ht hx
    exact ⟨hm,he.trans (mul_le_mul_of_nonneg_right h (wholeFirst.nonneg _))⟩
  · intro y hy
    obtain ⟨hm,he⟩ := tensor_lp a h₀ hr.1 hy
    exact ⟨hm,he.trans (mul_le_mul_of_nonneg_right (by linarith only [h])
      ((fractionalClass Tensor volume r).nonneg _))⟩
  intro x hx z hz y hy
  have hm := (tensor_lp a h₀ hr.1 hy).1
  let F := fun j => componentMul j x (wholePartial j y)
  let R := planeLp 0 x*planeGradLow r y+planeLp r z*planeGradLp r y
  have he (j : Fin 2) : F j ∈ (wholeLow r).space ∧ (wholeLow r).size (F j) ≤ A^3*R := by
    obtain ⟨hj,h₂,h₃⟩ := partial_factors hy hm j
    obtain ⟨hf,hg⟩ := rough_column B a p go hc ha hr hx hz hj j
    exact ⟨hf,hg.trans (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left h₂ ENNReal.toReal_nonneg)
      (mul_le_mul_of_nonneg_left h₃ ENNReal.toReal_nonneg)) (by positivity))⟩
  refine ⟨(wholeLow r).space.add_mem (he 0).1 (he 1).1,?_⟩
  apply ((wholeLow r).add _ (he 0).1 _ (he 1).1).trans
  exact (add_le_add (he 0).2 (he 1).2).trans_eq (by dsimp [R]; ring)

end CNSAV.Domain
