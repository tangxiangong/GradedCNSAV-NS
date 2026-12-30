import CNSAV.DualWork

/-! The dual energy identity on any closed subinterval, including those whose endpoints have only mass regularity. -/

namespace CNSAV.Domain
open Spatial MeasureTheory Filter Set Metric
open scoped RealInnerProductSpace ENNReal Topology

namespace Energy
variable {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T t s δ : ℝ} {n : ℕ}
variable {J : V →L[ℝ] H} {f g : ℝ → H} {v w : ℝ → V}
    {d e : ℝ → V →L[ℝ] ℝ}

variable (p : Path J T f v d)
include p

/-- Integrate the dual pairing on an arbitrary part of the time interval. -/
theorem Path.segment (hj : Function.Injective J) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    ‖f t‖^2-‖f s‖^2=2*(∫ r in Ioc s t, d r (v r)) := by
  have h₀ := p.balance hj ⟨hs,hst.trans ht⟩
  have h₁ := p.balance hj ⟨hs.trans hst,ht⟩
  have he := setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (p.work.mono_set (Ioc_subset_Ioc_right (hst.trans ht)))
    (p.work.mono_set (Ioc_subset_Ioc hs ht))
  rw [Ioc_union_Ioc_eq_Ioc hs hst] at he
  linarith only [h₀,h₁,he]

end Energy

end CNSAV.Domain
