import CNSAV.ContinuumEnergy
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The exact dissipation integral, including the trace at time zero for mass data. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {T U A C s t r α β : ℝ} {x y u v w z : Velocity Ω}
    {f g : ℝ → Velocity Ω}

variable (a : Solution x T f) (hs : strong Ω ≤ bounded Ω)
include a hs

/-- Exact kinetic energy through the initial endpoint. The sign of
the derivative of the mass deficit gives integrability on the full
interval, without a trace for the gradient at zero. -/
theorem Solution.dissipation (ht : t ∈ Icc 0 T) :
    IntegrableOn (fun s => ‖grad Ω (f s)‖^2) (Ioc 0 t) ∧
    ‖f t‖^2+2*(∫ s in Ioc 0 t, ‖grad Ω (f s)‖^2)=‖x‖^2 := by
  let m (s : ℝ) := -(‖f s‖^2)/2
  let D (s : ℝ) := ‖grad Ω (f s)‖^2
  have hc : ContinuousOn m (Icc 0 t) :=
    (((a.continuous.mono (Icc_subset_Icc_right ht.2)).norm.pow 2).neg).div_const 2
  have hd : ∀ s ∈ Ioo 0 t, HasDerivAt m (D s) s := by
    intro s h
    have h' := ((a.kinetic hs (show s ∈ Ioo 0 T from ⟨h.1,h.2.trans_le ht.2⟩)).neg).div_const 2
    convert h' using 1
    dsimp [D]
    ring
  have hi := intervalIntegral.integrableOn_deriv_of_nonneg hc hd (fun s _ => sq_nonneg _)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hc hd
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr hi)
  rw [intervalIntegral.integral_of_le ht.1] at he
  dsimp [m] at he
  rw [a.initial] at he
  refine ⟨hi,?_⟩
  change ‖f t‖^2+2*(∫ s in Ioc 0 t, D s)=‖x‖^2
  rw [he]
  ring

/-- The mass remains bounded by the prescribed initial mass. -/
theorem Solution.mass_bound (ht : t ∈ Icc 0 T) : ‖f t‖ ≤ ‖x‖ := by
  have hd := (a.dissipation hs ht).2
  have hn : 0 ≤ ∫ s in Ioc 0 t, ‖grad Ω (f s)‖^2 :=
    integral_nonneg fun _ => sq_nonneg _
  nlinarith only [hd,hn,norm_nonneg (f t),norm_nonneg x]

end CNSAV.Domain
