import CNSAV.DiscreteSlope
import CNSAV.ExactSlope

/-! A positive lower bound at some node of a fixed compact
subinterval. The proof gives a uniform obstruction, stronger than
failure of a limit by contradiction. -/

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

/-- Quantitative incompatibility of the two tested increments
with small endpoint errors. -/
theorem incompatible_increments {a b c d p q : ℝ}
    (hs : η*(δ/4) ≤ η*(b-a)) (he : 2*ε*‖z‖ < η*(δ/4))
    (hd : -C*(b-a) ≤ q-p) (hc : d-c ≤ -(C+η)*(b-a))
    (hl : |p-c| ≤ ε*‖z‖) (hr : |q-d| ≤ ε*‖z‖) : False := by
  rw [abs_le] at hl hr
  linarith

/-- A single comparison run must have an error above ε somewhere
in the closed time interval. The level needs only the upper drift
bound at that particular spatial discretization. -/
theorem Run.interior_error (b : Run l g x) (hs : b.deficit)
    (a₁ : Solution x T f) (hd : TraceDensity Ω) (hz : z ∈ core Ω Plane) (hp : z ∈ free Ω)
    (hδ : 0 < δ) (hδ' : δ < T) (hη : 0 < η) (hρ : 0 < ρ)
    (he : ε ≤ nodeRadius T α A₀ ρ) (he' : 2*ε*‖z‖ < η*(δ/4))
    (hc : ∀ s ∈ Icc 0 δ, ‖f s-x‖ ≤ nodeRadius T α A₀ ρ)
    (exact : ∀ v, ‖v-x‖ ≤ ρ → C+η ≤ drift z v)
    (discrete : ∀ v w : Velocity Ω, ‖v-x‖ ≤ ρ → ‖w-x‖ ≤ ρ →
      ∀ c : ℝ, |c| ≤ 1/2 → l.diffusion z v+c*l.trilinear z w w ≤ C)
    (fine : g.size ≤ δ/8) :
    ∃ i, 1 ≤ i ∧ i ≤ g.N+2 ∧ g.t i ∈ Icc (δ/4) δ ∧ ε < ‖b.velocity i-f (g.t i)‖ := by
  obtain ⟨i,j,h⟩ := g.span hδ hδ' fine
  have hi := h.left
  have hj := h.order
  have he₁ := h.node (n := i) (by omega) hj.le
  have he₂ := h.node (n := j) (by omega) le_rfl
  have ht : 0 < g.t i := by linarith only [he₁.1,hδ]
  have hlt : g.t i < g.t j := by linarith only [h.length,hδ]
  have h₀ := a₁.increment (C := C) (η := η) l.boundedness hd hz hp ht hlt (he₂.2.trans_lt hδ')
    (by
      intro s h'
      have hv := hc s ⟨(ht.trans h'.1).le,h'.2.le.trans h.stop⟩
      apply exact _ (hv.trans _)
      have hm := Schedule.one_multiplier T α A₀
      unfold nodeRadius
      rw [div_le_iff₀ (by have := zero_lt_one.trans_le hm; positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left hm hρ.le,hρ])
  by_contra! bad
  have err (r : ℕ) (hr : i-1 ≤ r) (hr' : r ≤ j) :
      ‖b.velocity r-f (g.t r)‖ ≤ ε :=
    bad r (by omega) (hr'.trans h.right) (h.node hr hr')
  have near (r : ℕ) (hr : i-1 ≤ r) (hr' : r ≤ j) :
      ‖b.velocity r-x‖ ≤ 2*nodeRadius T α A₀ ρ := by
    have h₁ := h.node hr hr'
    have h₂ := hc _ ⟨by linarith only [h₁.1,hδ],h₁.2⟩
    rw [two_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (f (g.t r)) _).trans
      (add_le_add ((err r hr hr').trans he) h₂)
  have node (r : ℕ) (hr : i-1 ≤ r) (hr' : r ≤ j) :
      |⟪b.velocity r,z⟫-⟪f (g.t r),z⟫| ≤ ε*‖z‖ := by
    rw [← inner_sub_left]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (err r hr hr') (norm_nonneg _))
  exact incompatible_increments (mul_le_mul_of_nonneg_left h.length hη.le) he'
    (b.increment hs hρ hi hj.le h.right near discrete) h₀
    (node i (by omega) hj.le) (node j (by omega) le_rfl)

end CNSAV.Domain
