import CNSAV.GradientContinuity

/-! The physical derivative in the continuous dual, with its mass–gradient estimate for no-slip solenoidal tests. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {T U A C s t r α β : ℝ} {x y u v w z : Velocity Ω}
    {f g : ℝ → Velocity Ω}
namespace Energy

/-- The continuous time derivative projected into V' via the mass pairing. -/
noncomputable def rate (f : ℝ → Velocity Ω) (t : ℝ) := pivot (mass Ω) (deriv f t)

variable (a : Solution x T f) (hs : strong Ω ≤ bounded Ω)

include a in
/-- The pressure-free velocity equation in the actual strong dual of V. -/
theorem rate_test (ht : t ∈ Ioo 0 T) (v : space Ω) :
    rate f t v+⟪grad Ω (f t),grad Ω (mass Ω v)⟫+⟪advect Ω (f t) (f t),mass Ω v⟫=0 := by
  obtain ⟨y,hy,he⟩ := a.equation t ht
  rw [rate,pivot_apply,hy.deriv]
  exact he _ (member v).1 (free_div (member v).1 (member v).2)

include a hs in
/-- The L² mass bound costs only one gradient in the dual derivative
estimate. The proof moves the convection derivative onto the test. -/
theorem rate_bound (g : Gagliardo Ω (1/2) C) (ht : t ∈ Ioo 0 T) :
    ‖rate f t‖ ≤ (1+C^2*‖x‖)*‖grad Ω (f t)‖ := by
  let u := f t
  have hx := a.mass_bound hs (Ioo_subset_Icc_self ht)
  have hu := a.regular t (Ioo_subset_Ioc_self ht)
  have hp := a.solenoidal (trace_density Ω) (Ioo_subset_Ioc_self ht)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hv := (member v).1
  have h₁ : ‖⟪advect Ω u u,mass Ω v⟫‖ ≤
      C^2*‖x‖*‖grad Ω u‖*‖grad Ω (mass Ω v)‖ := by
    rw [skew (trace_density Ω) _ (hs hu) (helm_fixed.mpr hp) _ hu.1 _ hv,
      norm_neg,Real.norm_eq_abs,← transport_strong (hs hu)]
    have h := holder g hu.1 (mass Ω v) hu.1
    rw [← sq] at h
    exact h.trans (mul_le_mul_of_nonneg_right ((fourth g hu.1).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (sq_nonneg _))
        (norm_nonneg _))) (norm_nonneg _))
  have h₂ := rate_test a ht v
  have he : rate f t v= -(⟪grad Ω u,grad Ω (mass Ω v)⟫+⟪advect Ω u u,mass Ω v⟫) := by
    unfold u
    linarith only [h₂]
  rw [he,norm_neg]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_inner_le_norm _ _) h₁).trans
  rw [gradient]
  change ‖grad Ω u‖*‖v‖+C^2*‖x‖*‖grad Ω u‖*‖v‖ ≤ (1+C^2*‖x‖)*‖grad Ω u‖*‖v‖
  exact le_of_eq (by ring)

end Energy

end CNSAV.Domain
