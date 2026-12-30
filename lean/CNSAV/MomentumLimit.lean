import CNSAV.EndpointObservations
import CNSAV.SummedComparison
import CNSAV.TestedIntegral

/-! The two limits in the integral contradiction to unpredicted positive-time convergence. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Paper Paper.Partition
variable {A α G T R ε δ s t : ℝ} {e : Element} {l : Level Ω A e}
    {L : ℕ → Level Ω A e} {x y z : Velocity Ω} {f : ℝ → Velocity Ω}
    {g : Schedule T α G} {grids : ℕ → Schedule T α G} {i m n : ℕ}
    {b : ∀ i, Run (L i) (grids i) x}
namespace LocalComparison
variable (h : LocalComparison b f s t)
    (p : Refinement L) (d : TestDense (helm Ω) (core Ω Plane))
    (hd : TraceDensity Ω) (hz : z ∈ core Ω Plane) (hp : z ∈ free Ω)
include h
include p d hd hz hp

/-- Hypothetical local convergence would force the time increment
plus diffusion to converge to minus the signed convection integral.
The absolute convection sum converges separately. -/
theorem momentum_limits :
    Tendsto (fun i => (b i).balance z s t) atTop
      (𝓝 (-(∫ r in s..t, weakLoad (f r) (f r) z))) ∧
    Tendsto (fun i => (grids i).innerSum s t (fun n => |(b i).testConvection z n|))
      atTop (𝓝 (∫ r in s..t, |weakLoad (f r) (f r) z|)) := by
  obtain ⟨h₁,h₂⟩ := h.cell_limits p d hd hz hp
  have hc : ContinuousOn (fun r => ⟪-laplace Ω z,f r⟫) (Icc s t) :=
    continuousOn_const.inner h.continuous
  have hx := h₁.integral h.order hc h.fine h.inner
  have hy := h₂.integral h.order (continuous_weakLoad h.continuous z).abs h.fine h.inner
  have h₃ := h.traces.2.inner (𝕜 := ℝ) (tendsto_const_nhds (x := z))
  have h₄ := h.traces.1.inner (𝕜 := ℝ) (tendsto_const_nhds (x := z))
  rw [← h.exact.tested_integral (L 0).boundedness hd hz hp h.pos h.order h.stop]
  exact ⟨(h₃.sub h₄).add hx,hy⟩

/-- The half-factor on each individual step survives the passage
to the limit without taking a limit of the computed scalars. -/
theorem half_integral (loss : ∀ i, (b i).deficit) :
    |∫ r in s..t, weakLoad (f r) (f r) z| ≤
      (1:ℝ)/2*(∫ r in s..t, |weakLoad (f r) (f r) z|) := by
  obtain ⟨hl,hr⟩ := h.momentum_limits p d hd hz hp
  have he := le_of_tendsto_of_tendsto hl.abs (hr.const_mul ((1:ℝ)/2))
    (h.inner.mono fun i hi => (b i).summed_bound hi (loss i) z)
  rwa [abs_neg] at he

/-- On any interval of strictly positive tested convection the
two integral statements are incompatible. -/
theorem impossible (loss : ∀ i, (b i).deficit)
    (hδ : 0 < δ) (hh : ∀ r ∈ Icc s t, δ ≤ weakLoad (f r) (f r) z) : False := by
  have h₁ := h.half_integral p d hd hz hp loss
  have he : (∫ r in s..t, |weakLoad (f r) (f r) z|)=
      ∫ r in s..t, weakLoad (f r) (f r) z := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le h.order.le]
    exact fun r hr => abs_of_pos (hδ.trans_le (hh r hr))
  have hm := intervalIntegral.integral_mono_on h.order.le
    (intervalIntegrable_const (c := δ) (μ := volume))
    (ContinuousOn.intervalIntegrable_of_Icc h.order.le (continuous_weakLoad h.continuous z)) hh
  rw [intervalIntegral.integral_const,smul_eq_mul] at hm
  have hp' := (mul_pos (sub_pos.mpr h.order) hδ).trans_le hm
  rw [he,abs_of_pos hp'] at h₁
  linarith only [h₁,hp']

end LocalComparison

end CNSAV.Domain
