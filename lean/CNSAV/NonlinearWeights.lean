import CNSAV.LocalTest

/-! Separating the two Oseen products before converting to nodal energies. -/

namespace CNSAV.Paper
open scoped RealInnerProductSpace BigOperators
open LocalLoad DiscreteInitial

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {N n cut : ℕ} {t : ℕ → ℝ} {τ α K R C p γ a b ρ δ ε : ℝ}
    {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {Z : Seminorm ℝ V}
    {L D : V →ₗ[ℝ] V} {u₀ : V} {u : ℝ → V} {U P : ℕ → V} {S : ℕ → ℝ}

/-- Common coefficient of the two Oseen products before conversion
to old and new weighted node energies. -/
noncomputable def productFactor (K R : ℝ) :=
  2*(K*(1+savLimit R))^2

/-- Square the two physical product estimates with a bounded scalar
multiplier. The input z is the unprojected supremum plus gradient. -/
theorem two_products {s z q v F : ℝ} (hk : 0 ≤ K) (hs : 0 ≤ s)
    (hz : 0 ≤ z) (hq : 0 ≤ q) (hv : 0 ≤ v) (hf : 0 ≤ F)
    (h : F ≤ K*z*q+s*(K*z*v)) (hc : s ≤ savLimit R) :
    F^2 ≤ productFactor K R*z^2*(q^2+v^2) := by
  have hh : F ≤ K*(1+savLimit R)*z*(q+v) := by
    apply h.trans
    linarith only [mul_le_mul_of_nonneg_right hc (mul_nonneg (mul_nonneg hk hz) hv),
      mul_nonneg (hs.trans hc) (mul_nonneg (mul_nonneg hk hz) hq),
      mul_nonneg (mul_nonneg hk hz) hv]
  apply (pow_le_pow_left₀ hf hh 2).trans
  unfold productFactor
  linarith only [sq_nonneg (K*(1+savLimit R)*z*(q-v))]

/-- In the second line of the nonlinear bound the stage and Stokes
resolvent cost two adjacent energies. The factor O comes from the
previous maximum via the weighted old-velocity inequality. -/
theorem nonlinear_weights {x y k z q v X Y M O : ℝ}
    (hx : 0 < x) (hy : 0 ≤ y) (hk : 0 ≤ k) (ha : 1 ≤ a) (hp : 0 ≤ p)
    (hxy : x ≤ a*y) (hc : 0 ≤ C)
    (hq : 0 ≤ q) (hv : 0 ≤ v)
    (h₁ : q ≤ X+Y) (h₂ : v ≤ Y)
    (hM : M=x^p*X^2+y^p*Y^2) (hz : x*z^2 ≤ O*δ^(1/p)) :
    C*k*x^p*z^2*(q^2+v^2) ≤ 3*C*a^p*O*(k/x)*δ^(1/p)*M := by
  have hM₀ : 0 ≤ M := by rw [hM]; positivity
  have hm : x^p*(q^2+v^2) ≤ 3*a^p*M := by
    have h' := Real.rpow_le_rpow hx.le hxy hp
    rw [Real.mul_rpow (zero_le_one.trans ha) hy] at h'
    have h := Real.rpow_le_rpow hx.le (le_mul_of_one_le_left hx.le ha) hp
    rw [Real.mul_rpow (zero_le_one.trans ha) hx.le] at h
    rw [hM]
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq h₁ 2) (Real.rpow_nonneg hx.le p),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv h₂ 2) (Real.rpow_nonneg hx.le p),
      mul_nonneg (Real.rpow_nonneg hx.le p) (sq_nonneg (X-Y)),
      mul_le_mul_of_nonneg_right h (sq_nonneg X),mul_le_mul_of_nonneg_right h' (sq_nonneg Y),
      mul_nonneg (Real.rpow_nonneg hx.le p) (sq_nonneg X)]
  calc
    _ = C*(k/x)*(x*z^2)*(x^p*(q^2+v^2)) := by field_simp
    _ ≤ C*(k/x)*(O*δ^(1/p))*(3*a^p*M) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hz (by positivity)) hm
        (by positivity) (mul_nonneg (by positivity) ((by positivity : 0 ≤ x*z^2).trans hz))
    _ = _ := by ring

end CNSAV.Paper
