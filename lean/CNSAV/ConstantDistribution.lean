import CNSAV.TimeSeparation

/-! Zero distributional time derivative implies equality to the initial trace for continuous scalar paths. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open scoped Interval
namespace Temporal
variable {T t a b c : ℝ} {f g φ ψ d : ℝ → ℝ}

variable (ht : 0 < T) (hc : ContinuousOn f (Icc 0 T))
    (h : ∀ φ, Test T φ → (∫ s in Ioc 0 T, deriv φ s*f s)=0)
include ht hc h

/-- Removing the integral by one fixed test gives the proportionality
of the distribution to the integral functional. -/
theorem proportional (hψ : Test T ψ) (hφ : Test T φ) (hp : (∫ s, φ s) ≠ 0) :
    (∫ s in Ioc 0 T, ψ s*f s)=
      (∫ s, ψ s)/(∫ s, φ s)*(∫ s in Ioc 0 T, φ s*f s) := by
  let c := (∫ s, ψ s)/(∫ s, φ s)
  have hi : (∫ s, ψ s-c*φ s)=0 := by
    have ha := hψ.1.continuous.integrable_of_hasCompactSupport (μ := volume) hψ.2.1
    have hb := hφ.1.continuous.integrable_of_hasCompactSupport (μ := volume) hφ.2.1
    rw [integral_sub ha (hb.const_mul _),integral_const_mul,div_mul_cancel₀ _ hp,sub_self]
  obtain ⟨η,he,hd⟩ := Test.primitive ht (hψ.combine hφ c) hi
  have hz := h η he
  simp only [hd,sub_mul,mul_assoc] at hz
  rw [integral_sub (hψ.integrable hc) ((hφ.integrable hc).const_mul _),integral_const_mul] at hz
  exact sub_eq_zero.mp hz

/-- A continuous scalar distribution with zero derivative takes its
initial value everywhere on the closed interval. -/
theorem constant (t : ℝ) (hu : t ∈ Icc 0 T) : f t=f 0 := by
  obtain ⟨φ,hφ,hp⟩ := nonzero_test ht
  let c := (∫ s in Ioc 0 T, φ s*f s)/(∫ s, φ s)
  have hx : ∀ ψ, Test T ψ → (∫ s in Ioc 0 T, ψ s*(f s-c))=0 := by
    intro ψ hψ
    have hi : IntegrableOn ψ (Ioc 0 T) :=
      hψ.1.continuous.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    simp only [mul_sub]
    rw [integral_sub (hψ.integrable hc) (hi.mul_const _),proportional ht hc h hψ hφ hp,
      hψ.restrict,integral_mul_const]
    unfold c
    ring
  have he := separate ht (hc.sub continuousOn_const) hx
  exact (sub_eq_zero.mp (he t hu)).trans (sub_eq_zero.mp (he 0 (left_mem_Icc.mpr ht.le))).symm


end Temporal

end CNSAV.Domain
