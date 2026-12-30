import CNSAV.TestSeparation

/-! The continuum-side velocity obstruction via a scalar
mean value theorem on a positive time span. This uses neither a
time quadrature assumption nor a derivative at zero. -/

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
variable {s t₁ : ℝ} (a₁ : Solution x T f)
include a₁

/-- Continuity at the prescribed rough value gives a whole
positive interval on which the velocity stays in a given mass ball. -/
theorem Solution.initial_ball (ht : 0 < T) (he : 0 < ε) :
    ∃ δ, 0 < δ ∧ δ < T ∧ ∀ s ∈ Icc 0 δ, ‖f s-x‖ ≤ ε := by
  obtain ⟨r,hr,hh⟩ := Metric.continuousWithinAt_iff.mp
    (a₁.continuous 0 (left_mem_Icc.mpr ht.le)) _ he
  refine ⟨min (r/2) (T/2),by positivity,(min_le_right _ _).trans_lt (half_lt_self ht),?_⟩
  intro s hs
  rw [← a₁.initial,← dist_eq_norm]
  apply (hh ⟨hs.1,hs.2.trans ((min_le_right _ _).trans (half_lt_self ht).le)⟩ _).le
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hs.1]
  exact (hs.2.trans (min_le_left _ _)).trans_lt (half_lt_self hr)

/-- The time derivative of the scalar pairing is minus the
physical drift. The derivative of the spatial test is bounded. -/
theorem Solution.derivative (hs : strong Ω ≤ bounded Ω) (hd : TraceDensity Ω)
    (hz : z ∈ core Ω Plane) (hp : z ∈ free Ω) (ht : s ∈ Ioo 0 T) :
    HasDerivAt (fun t => ⟪f t,z⟫) (-drift z (f s)) s := by
  obtain ⟨y,hy,he⟩ := a₁.equation s ht
  have h₁ := a₁.regular s (Ioo_subset_Ioc_self ht)
  have h₂ := core_strong Ω hz
  have h := he z h₂.1 (free_div h₂.1 hp)
  rw [real_inner_comm (grad Ω z),laplace_parts hd h₂ h₁.1,
    advect_weak hd (hs h₁) (a₁.solenoidal hd (Ioo_subset_Ioc_self ht))
      h₁.1 h₂.1 (core_gradient hz)] at h
  rw [show -drift z (f s)=⟪y,z⟫ by unfold drift; linarith only [h]]
  simpa only [inner_zero_right,zero_add] using hy.inner ℝ (hasDerivAt_const s z)

/-- A strict lower bound for the drift gives a strict upper
bound for the tested continuum increment over any inner span. -/
theorem Solution.increment (hs : strong Ω ≤ bounded Ω) (hd : TraceDensity Ω)
    (hz : z ∈ core Ω Plane) (hp : z ∈ free Ω)
    (h₀ : 0 < s) (h₁ : s < t₁) (h₂ : t₁ < T)
    (bound : ∀ r ∈ Ioo s t₁, C+η ≤ drift z (f r)) :
    ⟪f t₁,z⟫-⟪f s,z⟫ ≤ -(C+η)*(t₁-s) := by
  have hc : ContinuousOn (fun r => ⟪f r,z⟫) (Icc s t₁) :=
    (a₁.continuous.mono (Icc_subset_Icc h₀.le h₂.le)).inner continuousOn_const
  have hv (r : ℝ) (hr : r ∈ Ioo s t₁) :
      HasDerivAt (fun t => ⟪f t,z⟫) (-drift z (f r)) r :=
    a₁.derivative hs hd hz hp ⟨h₀.trans hr.1,hr.2.trans h₂⟩
  obtain ⟨r,hr,he⟩ := exists_hasDerivAt_eq_slope _ _ h₁ hc hv
  rw [← (eq_div_iff (sub_pos.mpr h₁).ne').mp he]
  exact mul_le_mul_of_nonneg_right (neg_le_neg (bound r hr)) (sub_nonneg.mpr h₁.le)

end CNSAV.Domain
