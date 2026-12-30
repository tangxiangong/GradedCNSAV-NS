import CNSAV.ScalarPrimitive
import CNSAV.ConstantDistribution

/-! Equivalence of the time primitive and the distributional derivative on a finite interval with a continuous representative. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open scoped Interval
namespace Temporal
variable {T t a b c : ℝ} {f g φ ψ d : ℝ → ℝ}

/-- For continuous scalar paths, an integrable distributional
derivative is equivalent to a primitive with the actual initial value. -/
theorem derivative_iff (ht : 0 < T) (hc : ContinuousOn f (Icc 0 T))
    (hd : IntegrableOn d (Ioc 0 T)) :
    (∀ t ∈ Icc 0 T, f t=f 0+∫ s in Ioc 0 t, d s) ↔
    ∀ φ, Test T φ → (∫ s in Ioc 0 T, deriv φ s*f s)= -(∫ s in Ioc 0 T, φ s*d s) := by
  have he (φ : ℝ → ℝ) (h : Test T φ) : φ 0=0 ∧ φ T=0 :=
    ⟨h.zero (by simp),h.zero (by simp)⟩
  constructor
  · intro h φ hφ
    exact by_parts ht.le hc hd h hφ.1 (he φ hφ).1 (he φ hφ).2
  intro h
  let F (t : ℝ) := ∫ s in Ioc 0 t, d s
  have hi : IntegrableOn d (Icc 0 T) := by
    rw [IntegrableOn,← restrict_Ioc_eq_restrict_Icc]
    exact hd
  have hF : ContinuousOn F (Icc 0 T) := intervalIntegral.continuousOn_primitive hi
  have h₀ : F 0=0 := by simp [F]
  have hk (t : ℝ) (_ : t ∈ Icc 0 T) : F t=F 0+∫ s in Ioc 0 t, d s := by rw [h₀,zero_add]
  have hz (φ : ℝ → ℝ) (hφ : Test T φ) :
      (∫ s in Ioc 0 T, deriv φ s*(f s-F s))=0 := by
    have hg := (contDiff_infty_iff_deriv.mp hφ.1).2.continuous
    have hp {g : ℝ → ℝ} (k : ContinuousOn g (Icc 0 T)) :
        IntegrableOn (fun s => deriv φ s*g s) (Ioc 0 T) :=
      (hg.continuousOn.mul k).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    simp only [mul_sub]
    rw [integral_sub (hp hc) (hp hF),h φ hφ,
      by_parts ht.le hF hd hk hφ.1 (he φ hφ).1 (he φ hφ).2,sub_self]
  intro t hu
  have he' := constant ht (hc.sub hF) hz t hu
  rw [h₀,sub_zero] at he'
  exact sub_eq_iff_eq_add.mp he'


end Temporal

end CNSAV.Domain
