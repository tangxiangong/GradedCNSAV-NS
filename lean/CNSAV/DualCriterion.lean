import CNSAV.DualWork

/-! A dual derivative majorized by the Dirichlet norm belongs to time-L². Its primitive recovers the mass trace by the endpoint fundamental theorem. -/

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

variable {C : ℝ} (hc : ContinuousOn f (Icc 0 T))
    (hi : IntegrableOn (fun t => ‖v t‖^2) (Ioc 0 T))
    (hg : ContinuousOn (deriv f) (Ioc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt f (deriv f t) t)
    (hb : ∀ t ∈ Ioo 0 T, ‖pivot J (deriv f t)‖ ≤ C*‖v t‖)

include hi hg hb

/-- A bound by a fixed multiple of the energy norm suffices for
dual time regularity all the way down to zero. -/
theorem derivative_L2 :
    MemLp (fun t => pivot J (deriv f t)) 2 (volume.restrict (Ioc 0 T)) := by
  have hk : ContinuousOn (fun t => pivot J (deriv f t)) (Ioc 0 T) :=
    (pivot J).continuous.comp_continuousOn hg
  have hm := hk.aestronglyMeasurable (μ := volume) measurableSet_Ioc
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  apply (hi.const_mul (C^2)).mono' (hm.norm.pow 2)
  rw [← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t hu
  rw [Pi.pow_apply,Real.norm_of_nonneg (sq_nonneg _),← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hb t hu) 2

include hc hd

/-- Integrate in V' where the derivative is integrable, using only
mass continuity at zero and the strong derivative at interior times. -/
theorem derivative_primitive (hu : t ∈ Icc 0 T) :
    pivot J (f t)=pivot J (f 0)+∫ s in Ioc 0 t, pivot J (deriv f s) := by
  have hint : IntegrableOn (fun s => pivot J (deriv f s)) (Ioc 0 t) :=
    ((derivative_L2 hi hg hb).mono_measure
      (Measure.restrict_mono_set volume (Ioc_subset_Ioc_right hu.2))).integrable (by norm_num)
  have h₁ : ContinuousOn (fun s => pivot J (f s)) (Icc 0 t) :=
    (pivot J).continuous.comp_continuousOn (hc.mono (Icc_subset_Icc_right hu.2))
  have h₂ (s) (h : s ∈ Ioo 0 t) :
      HasDerivAt (fun s => pivot J (f s)) (pivot J (deriv f s)) s :=
    (pivot J).hasFDerivAt.comp_hasDerivAt s (hd s ⟨h.1,h.2.trans_le hu.2⟩)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.1 h₁ h₂
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hu.1).mpr hint)
  rw [intervalIntegral.integral_of_le hu.1] at he
  rw [he,add_sub_cancel]

/-- Construct both time-L² fields and their primitive identity. -/
theorem path_of_derivative (hp : ∀ t ∈ Icc 0 T, f t ∈ closure (Set.range J))
    (hv : ContinuousOn v (Ioc 0 T)) (he : ∀ t ∈ Ioc 0 T, J (v t)=f t) :
    Path J T f v (fun t => pivot J (deriv f t)) :=
  ⟨hc,hp,(memLp_two_iff_integrable_sq_norm (hv.aestronglyMeasurable measurableSet_Ioc)).mpr hi,
    ae_restrict_of_forall_mem measurableSet_Ioc he,derivative_L2 hi hg hb,
    fun _ hu => derivative_primitive hc hi hg hd hb hu⟩

end Energy

end CNSAV.Domain
