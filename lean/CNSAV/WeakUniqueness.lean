import CNSAV.WeakDifference
import CNSAV.ContinuousBudget
import CNSAV.Literature

/-! Uniqueness and the exact accumulated dissipation for all solutions in the weak class of the introduction. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {T U A C s t r α β : ℝ} {x y u v w z : Velocity Ω}
    {f g : ℝ → Velocity Ω}

/-- Two weak solutions with the same solenoidal datum agree, without
any assumed energy inequality or positive-time regularity. -/
theorem WeakSolution.unique (h : WeakSolution x T f) (k : WeakSolution x T g) :
    EqOn f g (Icc 0 T) := by
  obtain ⟨C,a⟩ := Literature.gagliardo Ω (t := 1/2) ⟨by norm_num,by norm_num⟩
  obtain ⟨hf,V,D,p,h⟩ := (weak_iff_path a).mp h
  obtain ⟨hg,W,E,q,k⟩ := (weak_iff_path a).mp k
  have hc : ContinuousOn (fun t => ‖f t-g t‖^2) (Icc 0 T) :=
    (p.continuous.sub q.continuous).norm.pow 2
  have hb : ContinuousOn (fun t => C^4/2*‖f t‖^2) (Icc 0 T) :=
    continuousOn_const.mul (p.continuous.norm.pow 2)
  intro t ht
  have he := Energy.zero_error hc hb (by simp [hf,hg]) (fun _ => sq_nonneg _)
    (fun _ _ hs hst ht _ hm => Energy.compare a p h q k hs hst ht hm) ht
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp he))

/-- Weak solutions satisfy the kinetic identity in the original
gradient norm, integrated from the mass trace at zero. -/
theorem WeakSolution.energy (h : WeakSolution x T f) (ht : t ∈ Icc 0 T) :
    IntegrableOn (fun s => ‖grad Ω (f s)‖^2) (Ioc 0 t) ∧
    ‖f t‖^2+2*(∫ s in Ioc 0 t, ‖grad Ω (f s)‖^2)=‖x‖^2 := by
  obtain ⟨C,a⟩ := Literature.gagliardo Ω (t := 1/2) ⟨by norm_num,by norm_num⟩
  obtain ⟨hf,V,D,p,h⟩ := (weak_iff_path a).mp h
  have he : (fun s => ‖V s‖^2) =ᵐ[volume.restrict (Ioc 0 t)] fun s => ‖grad Ω (f s)‖^2 := by
    filter_upwards [(p.restrict ht.2).represents] with s hs
    rw [← hs,Energy.gradient]
    rfl
  have hi := (memLp_two_iff_integrable_sq_norm (p.restrict ht.2).state.1).mp
    (p.restrict ht.2).state
  refine ⟨hi.congr he,?_⟩
  rw [← integral_congr_ae he,Energy.dissipation a p h le_rfl ht.1 ht.2,hf]

end CNSAV.Domain
