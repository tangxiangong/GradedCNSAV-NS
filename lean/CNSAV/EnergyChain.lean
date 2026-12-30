import CNSAV.EnergyLimit
import CNSAV.EnergyProduct

/-! Energy chain rule for a Hilbert space continuously injected into a mass space. The dual vector is expressed in its Riesz coordinates. -/

namespace CNSAV.Domain
open Spatial MeasureTheory Filter Set Metric
open scoped RealInnerProductSpace ENNReal Topology

namespace Energy
variable {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T t s δ : ℝ} {n : ℕ}
variable (J : V →L[ℝ] H)
variable {f : ℝ → H} {w d : ℝ → V}

/-- The regularized endpoint term tends to the squared mass for
any value in the closure of the test space. -/
theorem trace_limit (q : Shifts (gram J) (ContinuousLinearMap.id ℝ V))
    {x : H} (hx : x ∈ closure (Set.range J)) :
    Tendsto (fun n => ⟪J.adjoint x,solve J q n (J.adjoint x)⟫) atTop (𝓝 (‖x‖^2)) := by
  simp_rw [J.adjoint_inner_left,← real_inner_self_eq_norm_sq]
  exact tendsto_const_nhds.inner (mass_limit J q hx)

/-- Convergence of the regularized derivative pairings. The product
of the two time-L² norms is an integrable majorant. -/
theorem work_limit (q : Shifts (gram J) (ContinuousLinearMap.id ℝ V))
    {μ : Measure ℝ} (hw : MemLp w 2 μ) (hd : MemLp d 2 μ) (he : ∀ᵐ t ∂μ, J (w t)=f t) :
    Tendsto (fun n => ∫ t, ⟪d t,solve J q n (J.adjoint (f t))⟫ ∂μ)
      atTop (𝓝 (∫ t, ⟪d t,w t⟫ ∂μ)) := by
  have hm : AEStronglyMeasurable f μ :=
    (J.continuous.comp_aestronglyMeasurable hw.1).congr he
  apply tendsto_integral_of_dominated_convergence (fun t => ‖d t‖*‖w t‖)
    (fun n => hd.1.inner ((solve J q n).continuous.comp_aestronglyMeasurable
      (J.adjoint.continuous.comp_aestronglyMeasurable hm))) (hd.norm.integrable_mul hw.norm)
  · intro n
    filter_upwards [he] with t ht
    rw [← ht]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (estimate J q n (w t)).1 (norm_nonneg _))
  · filter_upwards [he] with t ht
    rw [← ht]
    exact tendsto_const_nhds.inner (energy_limit J q (w t))

/-- Integrated chain rule, valid up to both rough endpoints. No
pointwise differentiability and no energy inequality is presumed. -/
theorem chain (hj : Function.Injective J) (ht : 0 ≤ T)
    (hw : MemLp w 2 (volume.restrict (Ioc 0 T)))
    (hd : MemLp d 2 (volume.restrict (Ioc 0 T)))
    (he : ∀ᵐ t ∂volume.restrict (Ioc 0 T), J (w t)=f t)
    (hp : ∀ t ∈ Icc 0 T, J.adjoint (f t)=J.adjoint (f 0)+∫ s in Ioc 0 t, d s)
    (h₀ : f 0 ∈ closure (Set.range J)) (hT : f T ∈ closure (Set.range J)) :
    ‖f T‖^2-‖f 0‖^2=2*(∫ t in Ioc 0 T, ⟪d t,w t⟫) := by
  obtain ⟨q⟩ := (gram_inverse J hj).shifts
  have h := (work_limit J q hw hd he).const_mul 2
  refine tendsto_nhds_unique ((trace_limit J q hT).sub (trace_limit J q h₀)) (h.congr ?_)
  exact fun n => (product (k := fun s => J.adjoint (f s)) ht
    (hd.integrable (by norm_num)) hp (symmetric J q n)).2

end Energy

end CNSAV.Domain
