import CNSAV.Agmon
import CNSAV.FamilyConstants

/-! Enlarging constants for ordinary interpolation, embedding and scalar product inequalities. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ} {hs : strong Ω ≤ bounded Ω}
open Scale
variable {t P : ℝ}

/-- A nonnegative coefficient multiplying a size may be increased
in an upper bound on a quadratic interpolation integral. -/
theorem budget_enlarge {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {L : Couple V} {x : V} (a : L.Budget x r C) (hc : 0 ≤ C) (ha : C ≤ A) :
    L.Budget x r A :=
  ⟨a.1,a.2.trans (pow_le_pow_left₀ hc ha 2)⟩

/-- Monotonicity of all four polygon estimates, including the higher
couple on the unrestricted space. -/
theorem OrdinaryInterpolation.enlarge (a : OrdinaryInterpolation Ω r C)
    (hc : 0 ≤ C) (ha : C ≤ A) : OrdinaryInterpolation Ω r A := by
  refine ⟨fun z hz => budget_enlarge (a.upper _ hz)
    (mul_nonneg hc ((sobolev Ω r).low.nonneg _))
    (mul_le_mul_of_nonneg_right ha ((sobolev Ω r).low.nonneg _)),?_,?_,?_⟩
  · intro z b hb ht
    obtain ⟨h,he⟩ := a.lower z b hb ht
    exact ⟨h,he.trans (mul_le_mul_of_nonneg_right ha hb)⟩
  · intro z hz b hb ht
    obtain ⟨h,he⟩ := a.higher z hz b hb ht
    exact ⟨h,he.trans (mul_le_mul_of_nonneg_right ha hb)⟩
  · intro z hz
    obtain ⟨h,he⟩ := a.embedding z hz
    exact ⟨h,he.trans (mul_le_mul_of_nonneg_right ha ((sobolev Ω r).low.nonneg _))⟩

/-- The density and membership assertions on the plane are unchanged
when enlarging the interpolation and embedding constants. -/
theorem OrdinaryPlane.enlarge (a : OrdinaryPlane r C) (hc : 0 ≤ C) (ha : C ≤ A) :
    OrdinaryPlane r A := by
  refine ⟨fun z hz => budget_enlarge (a.interpolation _ hz)
    (mul_nonneg hc ((wholeLow r).nonneg _))
    (mul_le_mul_of_nonneg_right ha ((wholeLow r).nonneg _)),a.smoothLow,a.smoothHigh,
    a.lowCore,a.highCore,?_,?_⟩
  · intro z hz
    exact ⟨(a.low _ hz).1,(a.low _ hz).2.trans
      (mul_le_mul_of_nonneg_right ha ((wholeLow r).nonneg _))⟩
  · intro z hz
    exact ⟨(a.high _ hz).1,(a.high _ hz).2.trans
      (mul_le_mul_of_nonneg_right ha ((wholeHigh r).nonneg _))⟩

/-- Monotonicity of the smooth scalar multiplier comparisons. -/
theorem SmoothPotential.enlarge (a : SmoothPotential r C) (ha : C ≤ A) :
    SmoothPotential r A := by
  refine ⟨?_,?_⟩
  · intro z hz
    exact ⟨(a.middle _ hz).1,(a.middle _ hz).2.trans
      (mul_le_mul_of_nonneg_right ha (wholeFirst.nonneg _))⟩
  · intro z hz
    obtain ⟨hf,h₁,h₂⟩ := a.equivalence z hz
    exact ⟨hf,h₁.trans (mul_le_mul_of_nonneg_right ha ENNReal.toReal_nonneg),
      h₂.trans (mul_le_mul_of_nonneg_right ha ((wholeLow r).nonneg _))⟩

/-- The two right-hand products of norms in the Schwartz rule
are nonnegative, so the estimate persists for any larger coefficient. -/
theorem GrafakosOh.enlarge (a : GrafakosOh r C) (ha : C ≤ A) : GrafakosOh r A := by
  intro hi f g
  exact (a hi f g).trans (mul_le_mul_of_nonneg_right ha
    (add_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)))

/-- Increase the zero extension constant without changing the map. -/
theorem ZeroExtension.enlarge (a : ZeroExtension Ω r C) (ha : C ≤ A) :
    ZeroExtension Ω r A := fun _ hz =>
  ⟨(a _ hz).1,(a _ hz).2.trans (mul_le_mul_of_nonneg_right ha ((sobolev Ω r).low.nonneg _))⟩

end CNSAV.Domain
