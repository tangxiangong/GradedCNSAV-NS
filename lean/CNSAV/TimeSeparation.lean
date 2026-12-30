import CNSAV.TimeTests

/-! The fundamental lemma for continuous functions of time, including endpoint identification and the constant mode. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open scoped Interval
namespace Temporal
variable {T t a b c : ℝ} {f g φ ψ d : ℝ → ℝ}

/-- Smooth interior tests separate continuous time traces, including
the endpoints, by the distributional fundamental lemma. -/
theorem separate (ht : 0 < T) (hc : ContinuousOn f (Icc 0 T))
    (h : ∀ ψ, Test T ψ → (∫ s in Ioc 0 T, ψ s*f s)=0) :
    ∀ t ∈ Icc 0 T, f t=0 := by
  have hi := (hc.mono Ioo_subset_Icc_self).locallyIntegrableOn (μ := volume) measurableSet_Ioo
  have he := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hi (by
    intro ψ hp hk hs
    have hp' : Test T ψ := ⟨hp,hk,hs⟩
    simp only [smul_eq_mul]
    exact (hp'.restrict f).symm.trans (h _ hp'))
  have hae : f =ᵐ[volume.restrict (Ioo 0 T)] (fun _ => (0:ℝ)) :=
    (ae_restrict_iff' measurableSet_Ioo).mpr he
  rw [restrict_Ioo_eq_restrict_Icc] at hae
  exact fun _ hu => Measure.eqOn_Icc_of_ae_eq volume ht.ne hae hc continuousOn_const hu

/-- A test with nonzero mass exists on every nondegenerate
interval, by separation applied to the constant one. -/
theorem nonzero_test (ht : 0 < T) :
    ∃ ψ, Test T ψ ∧ (∫ s, ψ s) ≠ 0 := by
  by_contra! h
  have he := separate (f := fun _ => 1) ht continuousOn_const (by
    intro ψ hp
    rw [hp.restrict]
    simpa only [mul_one] using h ψ hp) 0 (left_mem_Icc.mpr ht.le)
  exact one_ne_zero he

/-- A compact test paired with a continuous time function gives
an integrable product, with no conditions outside the interval. -/
theorem Test.integrable (h : Test T ψ) (hc : ContinuousOn f (Icc 0 T)) :
    IntegrableOn (fun s => ψ s*f s) (Ioc 0 T) :=
  (h.1.continuous.continuousOn.mul hc).integrableOn_Icc.mono_set Ioc_subset_Icc_self


end Temporal

end CNSAV.Domain
