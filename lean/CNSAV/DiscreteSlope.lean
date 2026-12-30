import CNSAV.ComparisonMomentum
import CNSAV.InteriorSpan

/-! A one-sided bound on the discrete tested increments
throughout the interior span, without passage to a Riemann sum. -/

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

/-- Radius used for each of the nodal and exact deviations from
the initial datum. It contains only the common grading constants. -/
noncomputable def nodeRadius (T α A₀ ρ : ℝ) := ρ/(4*Schedule.multiplier T α A₀)

/-- Positivity whenever the original mass radius is positive. -/
theorem nodeRadius_pos (T α A₀ : ℝ) (hr : 0 < ρ) : 0 < nodeRadius T α A₀ ρ := by
  have := zero_lt_one.trans_le (Schedule.one_multiplier T α A₀)
  unfold nodeRadius
  positivity

/-- Small nodal deviations force both comparison arguments into
the ball where the tested drifts are separated. -/
theorem Run.arguments (b : Run l g x) (hr : 0 < ρ) (lo : 2 ≤ n) (hi : n < g.N+2)
    (h : ∀ i, n-1 ≤ i → i ≤ n+1 → ‖b.velocity i-x‖ ≤ 2*nodeRadius T α A₀ ρ) :
    ‖b.average n-x‖ ≤ ρ ∧ ‖history g.t b.velocity n-x‖ ≤ ρ := by
  have hc := Schedule.one_multiplier T α A₀
  have hc' := zero_lt_one.trans_le hc
  have hn := h n (by omega) (by omega)
  constructor
  · refine (Schedule.average_near lo hn (h _ (by omega) le_rfl)).trans ?_
    unfold nodeRadius
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hc hr.le,hr]
  · refine (g.history_near lo hi hn (h _ le_rfl (by omega))).trans ?_
    unfold nodeRadius
    apply le_of_eq
    field_simp
    ring

/-- A uniform upper bound on the tested discrete drift gives a
lower bound for the sum of the momentum increments over [m,n]. -/
theorem Run.increment (b : Run l g x) (hs : b.deficit) (hr : 0 < ρ)
    (hm : 2 ≤ m) (hmn : m ≤ n) (hn : n ≤ g.N+2)
    (h : ∀ i, m-1 ≤ i → i ≤ n → ‖b.velocity i-x‖ ≤ 2*nodeRadius T α A₀ ρ)
    (bound : ∀ v w : Velocity Ω, ‖v-x‖ ≤ ρ → ‖w-x‖ ≤ ρ →
      ∀ c : ℝ, |c| ≤ 1/2 → l.diffusion z v+c*l.trilinear z w w ≤ C) :
    -C*(g.t n-g.t m) ≤ ⟪b.velocity n,z⟫-⟪b.velocity m,z⟫ := by
  induction n,hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    have h₁ := ih (by omega) (fun i hi hi' => h i hi (by omega))
    have h₂ := b.arguments hr (hm.trans hmn) hn (fun i hi hi' => h i (by omega) hi')
    have h₃ := bound _ _ h₂.1 h₂.2 _ (b.half hs (by omega) hn)
    have h₄ := mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr (g.grid.inc n hn).le)
    linarith only [h₁,h₄,b.momentum z hn]

end CNSAV.Domain
