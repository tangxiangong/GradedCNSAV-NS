import CNSAV.SmoothRule
import CNSAV.SeparatedNorm
import CNSAV.DomainProduct
import CNSAV.ConcreteDilation

/-! Ordinary full-space interpolation, smooth density and Sobolev embedding in the chosen intrinsic norms. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ} {hs : strong Ω ≤ bounded Ω}
variable {x y z : Whole Plane} {G H : Whole Tensor} {φ : Plane → ℝ} {f : Plane → Plane}
open Scale

/-- The unconstrained quadratic K-functional couple on the full plane. -/
noncomputable def wholeCouple : Couple (Whole Plane) :=
  ⟨wholeFirst.space,Norm.norm,wholeFirst.size⟩

/-- Classical full-space statements for 0 < r < 1/2. These are
the real interpolation theorem, the smooth core theorem, and
Sobolev embeddings on the plane. See McLean (2000), Chapter 3,
and Adams and Fournier (2003), Chapters 5 and 7. -/
structure OrdinaryPlane (r C : ℝ) : Prop where
  /-- Real interpolation on the plane, with no support requirement. -/
  interpolation : ∀ z ∈ (wholeLow r).space,
    wholeCouple.Budget z r (C*(wholeLow r).size z)
  /-- Smooth compact support implies membership at order r. -/
  smoothLow : planeSmooth ≤ (wholeLow r).space
  /-- Smooth compact support implies membership at order 1+r. -/
  smoothHigh : planeSmooth ≤ (wholeHigh r).space
  /-- Ordinary smooth density at order r. -/
  lowCore : Core (wholeLow r) planeSmooth
  /-- Ordinary smooth density at order 1+r. -/
  highCore : Core (wholeHigh r) planeSmooth
  /-- Fractional critical finite exponent. -/
  low : ∀ z ∈ (wholeLow r).space, MemLp z (index (1-r)) volume ∧
    planeLp (1-r) z ≤ C*(wholeLow r).size z
  /-- Supercritical Sobolev embedding with the full norm. -/
  high : ∀ z ∈ (wholeHigh r).space, MemLp z ⊤ volume ∧
    planeLp 0 z ≤ C*(wholeHigh r).size z

/-- Classical zero extension below the trace threshold. The domain
order is intrinsic and there is no zero trace assumption. See McLean
(2000), Lemma 3.32 and Theorem 3.33. -/
def ZeroExtension (Ω : Polygon) (r C : ℝ) :=
  ∀ u ∈ (sobolev Ω r).low.space, spread Ω Plane u ∈ (wholeLow r).space ∧
    (wholeLow r).size (spread Ω Plane u) ≤ C*(sobolev Ω r).low.size u

/-- Only fixed-space constants are needed to absorb the separation
factor and the dimension factor from the scalar product theorem. -/
noncomputable def planeCost (C : ℝ) := max (2*C) (C*separationCost)

/-- The cost dominates the original constants. -/
theorem planeCost_lower (hc : 0 ≤ C) : C ≤ planeCost C :=
  (le_mul_of_one_le_left hc one_le_two).trans (le_max_left _ _)

/-- The interpolation and zero-extension inputs for the solenoidal
projection refer to the very same whole-space couple. -/
theorem plane_extension (B : Radii Ω) (a : OrdinaryPlane r C) (e : ZeroExtension Ω r C)
    (hc : 0 ≤ C) (ha : C ≤ A) :
    Extension (planeMaps B) (sobolev Ω r) (wholeLow r) r A := by
  refine ⟨?_,fun z _ => le_add_of_nonneg_right (norm_nonneg _),?_⟩
  · intro _ u hu
    exact ⟨(e u hu).1,(e u hu).2.trans
      (mul_le_mul_of_nonneg_right ha ((sobolev Ω r).low.nonneg _))⟩
  · intro _ z hz
    have ht := (wholeLow r).nonneg z
    exact ⟨(a.interpolation z hz).1,(a.interpolation z hz).2.trans
      (pow_le_pow_left₀ (mul_nonneg hc ht) (mul_le_mul_of_nonneg_right ha ht) _)⟩

end CNSAV.Domain
