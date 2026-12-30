import CNSAV.WeakLimit
import CNSAV.Unpredicted

/-! A spatially diverging Schur complement. The resolvent
and both projected test factors are those of the actual first
backward Euler momentum equation. -/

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
open StartupLoss
variable {k a C : ℝ} {Z : ℕ → Velocity Ω} {τ α A₀ T : ℝ} {N : ℕ} {t : ℕ → ℝ}

/-- The unpredicted load at the first Euler step. -/
noncomputable def Level.first (l : Level Ω A e) (x : Velocity Ω) :=
  l.convection (l.projectTo x) (l.projectTo x)

/-- Apply the actual positive Stokes resolvent to the first load. -/
noncomputable def Level.response (l : Level Ω A e) (hk : 0 < k) (x : Velocity Ω) :=
  Classical.choose ((stokesShift_bijective l.space.identify hk.le zero_le_one).2 (l.first x))

/-- The response satisfies the shifted equation at the chosen step. -/
theorem Level.response_eq (l : Level Ω A e) (hk : 0 < k) (x : Velocity Ω) :
    stokesShift l.space.identify 1 k (l.response hk x)=l.first x :=
  Classical.choose_spec ((stokesShift_bijective l.space.identify hk.le zero_le_one).2 (l.first x))

/-- The scalar Schur quadratic form at one level. -/
noncomputable def Level.schur (l : Level Ω A e) (hk : 0 < k) (x : Velocity Ω) :=
  ⟪l.first x,l.response hk x⟫

/-- Nonnegativity follows from coercivity on the resolvent vector. -/
theorem Level.schur_nonneg (l : Level Ω A e) (hk : 0 < k) (x : Velocity Ω) :
    0 ≤ l.schur hk x := by
  have h := stokesShift_coercive l.space.identify hk.le zero_le_one (l.response hk x)
  rw [l.response_eq] at h
  exact (sq_nonneg _).trans h

/-- Every uniformly H¹ bounded test gives a Schur lower bound
with this common coefficient. -/
noncomputable def schurCost (A k C : ℝ) := C^2+k*((1+projectionCost A)*C)^2

/-- A positive coefficient is available even for the first test. -/
theorem schurCost_pos (hk : 0 < k) (hc : 1 ≤ C) (A : ℝ) : 0 < schurCost A k C := by
  have := zero_lt_one.trans_le hc
  unfold schurCost
  positivity

/-- Cauchy–Schwarz in the shifted energy, with the test stability
constant independent of its index and of the mesh diameter. -/
theorem Level.Estimates.schur_test (a : l.Estimates) (hk : 0 < k) (x : Velocity Ω)
    (hz : z ∈ dir Ω) (hs : z ∈ free Ω) (hc : firstNorm z ≤ C) :
    (l.trilinear z x x)^2 ≤ l.schur hk x*schurCost A k C := by
  have hb := test_bound l.space.identify hk.le zero_le_one (l.response_eq hk x) (l.projectTo z)
  have h₁ := (l.contraction z).trans
    ((le_add_of_nonneg_right (norm_nonneg (grad Ω z))).trans hc)
  have ha := zero_lt_one.trans_le a.one
  have hp : 0 ≤ 1+projectionCost A := by
    have := ritzCost_pos ha
    unfold projectionCost
    positivity
  have h₂ := (a.stable _ hz hs).trans (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_left (norm_nonneg z)).trans hc) hp)
  rw [mul_one] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left
    (add_le_add (pow_le_pow_left₀ (norm_nonneg _) h₁ 2)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h₂ 2) hk.le))
    (l.schur_nonneg hk x))

end CNSAV.Domain
