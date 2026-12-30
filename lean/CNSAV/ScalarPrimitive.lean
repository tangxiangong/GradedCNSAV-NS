import CNSAV.EnergyProduct

/-! Scalar integration by parts with an integrable derivative, derived by polarizing the Hilbert primitive identity. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open scoped Interval
namespace Temporal
variable {T t a b c : ℝ} {f g φ ψ d : ℝ → ℝ}

/-- The scalar kinetic identity for an indefinite integral, with a
possibly nonzero integration constant. -/
theorem kinetic (ht : 0 ≤ T) (hd : IntegrableOn d (Ioc 0 T))
    (h : ∀ t ∈ Icc 0 T, f t=f 0+∫ s in Ioc 0 t, d s) :
    IntegrableOn (fun s => f s*d s) (Ioc 0 T) ∧
    2*(∫ s in Ioc 0 T, f s*d s)=f T*f T-f 0*f 0 := by
  have he := Energy.product (B := ContinuousLinearMap.id ℝ ℝ) ht hd h (fun _ _ => rfl)
  simpa only [ContinuousLinearMap.id_apply,RCLike.inner_apply,conj_trivial] using he

/-- The boundary terms vanish for a smooth multiplier vanishing at
the two endpoints, while the other primitive needs only continuity. -/
theorem by_parts (ht : 0 ≤ T) (hc : ContinuousOn f (Icc 0 T))
    (hd : IntegrableOn d (Ioc 0 T)) (h : ∀ t ∈ Icc 0 T, f t=f 0+∫ s in Ioc 0 t, d s)
    (hp : ContDiff ℝ ∞ φ) (h₀ : φ 0=0) (hT : φ T=0) :
    (∫ s in Ioc 0 T, deriv φ s*f s)= -(∫ s in Ioc 0 T, φ s*d s) := by
  obtain ⟨hf,hg⟩ := contDiff_infty_iff_deriv.mp hp
  have hi : IntegrableOn (deriv φ) (Ioc 0 T) := hg.continuous.integrableOn_Icc.mono_set
    Ioc_subset_Icc_self
  have hk (t : ℝ) (hu : t ∈ Icc 0 T) : φ t=φ 0+∫ s in Ioc 0 t, deriv φ s := by
    rw [← intervalIntegral.integral_of_le hu.1,intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z _ => (hf z).hasDerivAt) (hg.continuous.intervalIntegrable 0 t),add_sub_cancel]
  have he (t : ℝ) (hu : t ∈ Icc 0 T) :
      (f+φ) t=(f+φ) 0+∫ s in Ioc 0 t, (d+deriv φ) s := by
    have hh := Ioc_subset_Ioc_right (a := (0:ℝ)) hu.2
    simp only [Pi.add_apply,integral_add (hd.mono_set hh) (hi.mono_set hh)]
    rw [h t hu,hk t hu]
    ring
  obtain ⟨ha,ha'⟩ := kinetic ht hd h
  obtain ⟨hb,hb'⟩ := kinetic ht hi hk
  have hj := (kinetic ht (hd.add hi) he).2
  have hl := hd.continuousOn_mul_of_subset hp.continuous.continuousOn
    isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self
  have hr := hi.mul_continuousOn_of_subset hc measurableSet_Ioc isCompact_Icc Ioc_subset_Icc_self
  have hx : (fun s => (f+φ) s*(d+deriv φ) s)=
      (fun s => (f s*d s+φ s*deriv φ s)+(deriv φ s*f s+φ s*d s)) := by
    funext s
    simp only [Pi.add_apply]
    ring
  rw [hx,integral_add (ha.add'' hb) (hr.add'' hl),integral_add ha hb,integral_add hr hl,
    Pi.add_apply,Pi.add_apply,h₀,hT,add_zero,add_zero] at hj
  rw [h₀,hT] at hb'
  linarith only [ha',hb',hj]


end Temporal

end CNSAV.Domain
