import CNSAV.WeakTrajectory

/-! Strong continuity in the gradient norm on the open positive interval and up to the terminal time, from mass continuity and strong spatial regularity. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {T U A C s t r α β : ℝ} {x y u v w z : Velocity Ω}
    {f g : ℝ → Velocity Ω}
variable (a : Solution x T f) (hg : RegularTrajectory T f) (hs : strong Ω ≤ bounded Ω)

include hg in
/-- The first positive-time derivative is mass-continuous through T. -/
theorem RegularTrajectory.first_continuous : ContinuousOn (deriv f) (Ioc 0 T) := by
  obtain ⟨_,_,h⟩ := hg 1
  intro s ht
  rw [← iteratedDeriv_one]
  exact (h s ht).1.continuousAt.continuousWithinAt

include a hg

/-- Weighted spatial regularity controls the derivative of a
difference by the mass difference on every positive-time neighborhood. -/
theorem Solution.gradient_continuous : ContinuousOn (fun t => grad Ω (f t)) (Ioc 0 T) := by
  obtain ⟨R,_,hr⟩ := hg 0
  have he (s) (h : s ∈ Ioc 0 T) : ‖laplace Ω (f s)‖ ≤ R/s := by
    refine (laplace_bound _).trans ((le_div_iff₀ h.1).mpr ?_)
    rw [mul_comm]
    simpa using (hr s h).2.2
  intro s ht
  have h₁ : Tendsto (fun t => R/t+R/s) (𝓝[Ioc 0 T] s) (𝓝 (R/s+R/s)) :=
    (tendsto_const_nhds.div (tendsto_id.mono_left nhdsWithin_le_nhds) ht.1.ne').add_const _
  have h₂ := tendsto_iff_norm_sub_tendsto_zero.mp
    ((a.continuous.mono Ioc_subset_Icc_self) s ht)
  have h := h₁.mul h₂
  rw [mul_zero] at h
  have hl : Tendsto (fun t => ‖grad Ω (f t)-grad Ω (f s)‖^2) (𝓝[Ioc 0 T] s) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun _ => sq_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin] with t hu
    have hv := (strong Ω).sub_mem (a.regular t hu) (a.regular s ht)
    rw [← map_sub,← real_inner_self_eq_norm_sq,laplace_parts (trace_density Ω) hv hv.1]
    apply (real_inner_le_norm _ _).trans
    rw [norm_neg,map_sub]
    exact mul_le_mul_of_nonneg_right
      ((norm_sub_le _ _).trans (add_le_add (he t hu) (he s ht))) (norm_nonneg _)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hk := hl.sqrt
  rw [Real.sqrt_zero] at hk
  exact hk.congr fun _ => Real.sqrt_sq (norm_nonneg _)

/-- Any energy-space representative of the velocity on the positive
interval is strongly measurable in the exact gradient norm. -/
theorem Solution.representative {V : ℝ → Energy.space Ω}
    (hv : ∀ t ∈ Ioc 0 T, Energy.mass Ω (V t)=f t) : ContinuousOn V (Ioc 0 T) := by
  intro s ht
  apply tendsto_subtype_rng.mpr
  have he (t) (hu : t ∈ Ioc 0 T) : grad Ω (f t)=(V t : MatrixField Ω) := by
    rw [← hv t hu,Energy.gradient]
  rw [← he _ ht]
  exact (a.gradient_continuous hg s ht).congr' (by
    filter_upwards [self_mem_nhdsWithin] with t hut using he t hut)

end CNSAV.Domain
