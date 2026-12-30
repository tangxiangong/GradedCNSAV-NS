import CNSAV.WeakLimit
import CNSAV.Schedule

/-! A strictly separated pair of tested drifts near the
rough datum. The argument uses a fixed mass ball and one smooth
test, uniformly for all sufficiently fine spatial levels. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {A : ℝ} {x y z : Velocity Ω} {K : Velocity Ω →L[ℝ] Velocity Ω}
open Paper
variable {e : Element} {l : Level Ω A e} {z₁ : Velocity Ω}
    {L : ℕ → Level Ω A e} {i₁ : ℕ}
variable {k a C : ℝ} {Z : ℕ → Velocity Ω} {τ α A₀ T : ℝ} {N : ℕ} {t : ℕ → ℝ}
variable {g : Schedule T α A₀} {n m : ℕ}
variable {η ρ δ ε : ℝ} {f : ℝ → Velocity Ω}

/-- The exact dissipative and transport terms paired with a
fixed smooth solenoidal test, extended to arbitrary mass velocities. -/
noncomputable def drift (z x : Velocity Ω) := ⟪-laplace Ω z,x⟫+weakLoad x x z

/-- Continuity in the mass argument for a fixed test. -/
theorem drift_continuous (z x : Velocity Ω) : ContinuousAt (drift z) x :=
  (tendsto_const_nhds.inner tendsto_id).add (weakLoad_tendsto tendsto_id tendsto_id z)

/-- One common neighborhood works for drift comparison and
all perturbations of the average and extrapolation. -/
structure Separation (L : ℕ → Level Ω A e) (x z : Velocity Ω) (C η ρ : ℝ) : Prop where
  /-- Strict gap in tested drift. -/
  gap : 0 < η
  /-- Positive mass radius independent of both discretizations. -/
  radius : 0 < ρ
  /-- Lower bound for exact velocities near the datum. -/
  exact : ∀ v, ‖v-x‖ ≤ ρ → C+η ≤ drift z v
  /-- A common upper bound for all sufficiently fine spatial
  levels, including both signs of the deficient scalar. -/
  discrete : ∀ᶠ n in atTop, ∀ v w : Velocity Ω, ‖v-x‖ ≤ ρ → ‖w-x‖ ≤ ρ →
    ∀ c : ℝ, |c| ≤ 1/2 → (L n).diffusion z v+c*(L n).trilinear z w w ≤ C

/-- The limiting quadratic term is positive, and half of it
cannot reproduce the full continuous drift. The proof allows
independent perturbations of the two numerical arguments. -/
theorem separated_arithmetic {D D₀ D₁ Q Q₀ Q₁ c η : ℝ}
    (he : η=Q/16) (hc : |c| ≤ 1/2)
    (h₁ : |D₀-D| < η) (h₂ : |Q₀-Q| < η)
    (h₃ : |D₁-D₀| < η) (h₄ : |Q₁-Q₀| < η) :
    D₁+c*Q₁ ≤ D+Q-2*η := by
  rw [abs_lt] at h₁ h₂ h₃ h₄
  have ha : 0 ≤ Q₁ := by linarith
  have hb := mul_le_mul_of_nonneg_right ((le_abs_self _).trans hc) ha
  linarith

/-- Choose the fixed radius first and then a single spatial tail.
The time partition does not enter either choice. -/
theorem Refinement.separation (p : Refinement L) (d : TestDense (helm Ω) (core Ω Plane))
    (hd : TraceDensity Ω) (hz : z ∈ core Ω Plane) (hp : z ∈ free Ω)
    (hx : x ∈ free Ω) (hb : 0 < weakLoad x x z) :
    ∃ C η ρ, Separation L x z C η ρ := by
  let η := weakLoad x x z/16
  let C := drift z x-2*η
  have he : 0 < η := by unfold η; positivity
  have h₁ : ∀ᶠ v in 𝓝 x, C+η < drift z v :=
    (drift_continuous z x).eventually (lt_mem_nhds (by unfold C; linarith))
  have h₂ : ∀ᶠ v in 𝓝 x, ‖v-x‖*(imageCost A*strongNorm z) < η := by
    have h : Continuous (fun v : Velocity Ω => ‖v-x‖*(imageCost A*strongNorm z)) := by fun_prop
    exact (h.tendsto x).eventually (gt_mem_nhds (by simpa using he))
  have h₃ : ∀ᶠ w in 𝓝 x, testCost A z*‖w-x‖*(‖w‖+‖x‖) < η := by
    have h : Continuous (fun w : Velocity Ω => testCost A z*‖w-x‖*(‖w‖+‖x‖)) := by fun_prop
    exact (h.tendsto x).eventually (gt_mem_nhds (by simpa using he))
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (h₁.and (h₂.and h₃))
  have hm (v : Velocity Ω) (hv : ‖v-x‖ ≤ r/2) : v ∈ Metric.ball x r := by
    rw [Metric.mem_ball,dist_eq_norm]
    exact hv.trans_lt (half_lt_self hr)
  refine ⟨C,η,r/2,he,half_pos hr,fun v hv => (hs (hm v hv)).1.le,?_⟩
  filter_upwards [Metric.tendsto_nhds.mp (p.diffusion d hd hz hp hx) _ he,
    Metric.tendsto_nhds.mp (p.first_load d hd hz hp hx) _ he] with n hD hQ
  rw [Real.dist_eq] at hD hQ
  intro v w hv hw c hc
  exact separated_arithmetic rfl hc hD hQ
    (((p.estimates n).linear (core_strong Ω hz) hp v x).trans_lt (hs (hm v hv)).2.1)
    (((p.estimates n).quadratic hd hz hp w x).trans_lt (hs (hm w hw)).2.2)

end CNSAV.Domain
