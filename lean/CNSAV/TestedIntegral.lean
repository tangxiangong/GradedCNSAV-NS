import CNSAV.ExactSlope

/-! The exact interior momentum integral with both diffusion and convection tested on the fixed compact field. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Paper Paper.Partition
variable {A α G T R ε δ s t : ℝ} {e : Element} {l : Level Ω A e}
    {L : ℕ → Level Ω A e} {x y z : Velocity Ω} {f : ℝ → Velocity Ω}

/-- Continuity of the scalar weak-form load along every
mass-continuous path, including its initial endpoint. -/
theorem continuous_weakLoad {S : Set ℝ} (hf : ContinuousOn f S) (z : Velocity Ω) :
    ContinuousOn (fun r => weakLoad (f r) (f r) z) S :=
  fun _ hr => weakLoad_tendsto (hf _ hr) (hf _ hr) z

/-- Interior integral form of the exact momentum equation. The
only regularity used to integrate the scalar derivative is continuity
of the two mass pairings. -/
theorem Solution.tested_integral (h : Solution x T f) (hb : strong Ω ≤ bounded Ω)
    (hd : TraceDensity Ω) (hz : z ∈ core Ω Plane) (hp : z ∈ free Ω)
    (h₁ : 0 < s) (h₂ : s < t) (h₃ : t < T) :
    ⟪f t,z⟫-⟪f s,z⟫+(∫ r in s..t, ⟪-laplace Ω z,f r⟫)=
      -(∫ r in s..t, weakLoad (f r) (f r) z) := by
  have hc := h.continuous.mono (Icc_subset_Icc h₁.le h₃.le)
  have hd₁ : IntervalIntegrable (fun r => ⟪-laplace Ω z,f r⟫) volume s t :=
    ContinuousOn.intervalIntegrable_of_Icc h₂.le (continuousOn_const.inner hc)
  have hd₂ := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) h₂.le
    (continuous_weakLoad hc z)
  have ha (r : ℝ) (hr : r ∈ Ioo s t) :
      HasDerivAt (fun t => ⟪f t,z⟫) (-drift z (f r)) r :=
    h.derivative hb hd hz hp ⟨h₁.trans hr.1,hr.2.trans h₃⟩
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    h₂.le (hc.inner continuousOn_const) ha ((hd₁.add hd₂).neg)
  rw [intervalIntegral.integral_neg] at he
  unfold drift at he
  rw [intervalIntegral.integral_add hd₁ hd₂] at he
  linarith only [he]

/-- The weak load remains above a fixed positive number in a mass
neighborhood of the chosen rough datum. -/
theorem positive_near (hx : 0 < weakLoad x x z) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ v, ‖v-x‖ ≤ ρ → weakLoad x x z/2 ≤ weakLoad v v z := by
  have ht : Tendsto (fun v => weakLoad v v z) (𝓝 x) (𝓝 (weakLoad x x z)) :=
    weakLoad_tendsto tendsto_id tendsto_id z
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp (ht.eventually (lt_mem_nhds (half_lt_self hx)))
  exact ⟨r/2,half_pos hr,fun v h =>
    le_of_lt (hh (by rw [Metric.mem_ball,dist_eq_norm]; exact h.trans_lt (half_lt_self hr)))⟩

end CNSAV.Domain
