import CNSAV.SmoothRadii

/-! A summable difference estimate for successively quartered radii. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ} {hs : strong Ω ≤ bounded Ω}
variable {x y z : Whole Plane} {G H : Whole Tensor} {φ : Plane → ℝ} {f : Plane → Plane}
variable {c t : Plane} {s d : ℝ} {B : Radii Ω}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {k l : Plane → ℝ} {X Y : Whole E}
variable {M H₀ D : ℝ}

variable (hm : 1 ≤ M) (hM : ∀ p, ‖density p‖ ≤ M^4)
    (hu : u ∈ dir Ω) (hg : grad Ω u ∈ finiteAt Ω Tensor (1/2))
include hm hM hu hg

/-- The same iterated average serves as the comparison point at
both radii. The estimate is uniform in the evaluation point. -/
theorem quarter_difference (hp : 0 < s) (t : Plane) :
    ‖convolve (scaledDensity ((s/2)^2)) (spread Ω Plane u) t-
      convolve (scaledDensity (s^2)) (spread Ω Plane u) t‖ ≤
      3*s*M*normAt (1/2) (grad Ω u) := by
  have hh := half_pos hp
  have a := scaled_density (sq_pos_of_pos hp)
  have b := scaled_density (sq_pos_of_pos hh)
  let x := spread Ω Plane u
  have h₁ := a.offset (b.smoothing x) (smoothed_slope hM hh hm hu hg) t
  have h₂ := b.offset (a.smoothing x) (smoothed_slope hM hp hm hu hg) t
  rw [a.toKernel.interchange b.toKernel] at h₁
  set D := normAt (1/2) (grad Ω u)
  have hd : 0 ≤ D := normAt_nonneg _ _
  have hm₀ := zero_lt_one.trans_le hm
  rw [show M/(s/2)*D*s^2=2*s*M*D by field_simp] at h₁
  rw [show M/s*D*(s/2)^2=s*M*D/4 by field_simp; ring,norm_sub_rev] at h₂
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add h₁ h₂).trans (by linarith only [show 0 ≤ s*M*D by positivity]))

/-- The difference bound gives the one-step estimate for a telescoping majorant. -/
theorem quarter_step (hp : 0 < s) (t : Plane) :
    ‖convolve (scaledDensity ((s/2)^2)) (spread Ω Plane u) t‖ +
        6*(s/2)*M*normAt (1/2) (grad Ω u) ≤
      ‖convolve (scaledDensity (s^2)) (spread Ω Plane u) t‖ +
        6*s*M*normAt (1/2) (grad Ω u) := by
  have h := (norm_sub_norm_le _ _).trans (quarter_difference hm hM hu hg hp t)
  linarith only [h]

/-- A single uniform majorant for all approximations at radii
(s 2⁻ⁿ)². The right side balances low and high frequencies. -/
theorem quarter_bound (hp : 0 < s) (n : ℕ) (t : Plane) :
    ‖convolve (scaledDensity ((s*(1/2:ℝ)^n)^2)) (spread Ω Plane u) t‖ ≤
      (M/s)^2*‖u‖ + 6*s*M*normAt (1/2) (grad Ω u) := by
  let F (d : ℝ) := ‖convolve (scaledDensity (d^2)) (spread Ω Plane u) t‖ +
    6*d*M*normAt (1/2) (grad Ω u)
  have h (n : ℕ) : F (s*(1/2:ℝ)^n) ≤ F s := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,← mul_assoc,mul_one_div]
      exact (quarter_step hm hM hu hg (by positivity) t).trans ih
  have h₁ := smoothed_value hM hp (spread Ω Plane u) t
  rw [LinearIsometry.norm_map] at h₁
  have h₂ := normAt_nonneg (1/2) (grad Ω u)
  have h₃ := zero_lt_one.trans_le hm
  exact (le_add_of_nonneg_right (by positivity)).trans
    ((h n).trans (add_le_add_right h₁ _))

end CNSAV.Domain
