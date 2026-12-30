import CNSAV.DualVelocity
import CNSAV.DualCriterion
import CNSAV.WeakUniqueness

/-! Identification of the strong positive-time trajectory with the weak solution, including its energy and dual derivative on the whole interval. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {T U A C s t r α β : ℝ} {x y u v w z : Velocity Ω}
    {f g : ℝ → Velocity Ω}
variable (a : Solution x T f) (hg : RegularTrajectory T f) (hs : strong Ω ≤ bounded Ω)
open Energy
variable (ht : 0 < T)

include a hg hs ht

/-- A physical trajectory yields a weak solution in the introduction's
exact class. The derivative is tested by its true strong-dual image.
No derivative or gradient of the initial value is used. -/
theorem Solution.weak (hx : x ∈ free Ω) : WeakSolution x T f := by
  obtain ⟨C,b⟩ := Literature.gagliardo Ω (t := 1/2) ⟨by norm_num,by norm_num⟩
  apply (weak_iff_path b).mpr
  have hf (s) (h : s ∈ Ioc 0 T) := a.solenoidal (trace_density Ω) h
  choose! V hv using fun s (h : s ∈ Ioc 0 T) =>
    represent (u := f s) ⟨(a.regular s h).1,hf s h⟩
  have he (s) (h : s ∈ Ioc 0 T) : grad Ω (f s)=(V s : MatrixField Ω) := by
    rw [← hv s h,gradient]
  have hi : IntegrableOn (fun s => ‖V s‖^2) (Ioc 0 T) := by
    apply (a.dissipation hs (right_mem_Icc.mpr ht.le)).1.congr
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t hu
    rw [he t hu]
    rfl
  have hb (s) (h : s ∈ Ioo 0 T) :
      ‖pivot (mass Ω) (deriv f s)‖ ≤ (1+C^2*‖x‖)*‖V s‖ := by
    have h' := rate_bound a hs b h
    rw [he s (Ioo_subset_Ioc_self h)] at h'
    exact h'
  have hd (s) (h : s ∈ Ioo 0 T) : HasDerivAt f (deriv f s) s := by
    obtain ⟨y,hy,_⟩ := a.equation s h
    rwa [hy.deriv]
  have hp (s) (h : s ∈ Icc 0 T) : f s ∈ closure (Set.range (mass Ω)) := by
    apply Energy.dense
    rcases eq_or_lt_of_le h.1 with rfl|hh
    · rwa [a.initial]
    · exact hf _ ⟨hh,h.2⟩
  refine ⟨a.initial,V,rate f,path_of_derivative a.continuous hi hg.first_continuous hd hb hp
    (a.representative hg hv) hv,?_⟩
  unfold Momentum
  rw [← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t hu v
  have h := Ioo_subset_Ioc_self hu
  have hr := rate_test a hu v
  rw [he t h,gradient v] at hr
  rw [hv t h,transport_strong (hs (a.regular t h))]
  exact hr

end CNSAV.Domain
