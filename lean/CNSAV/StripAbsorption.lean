import CNSAV.StripRecurrence

/-! Absorption at subcritical order after rescaling the masses of successive strips. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace BoundaryStrip
variable {B : Radii Ω} {r t d s K : ℝ} {N i j : ℕ}
    {x y z : Plane}
variable {g : Plane → ℝ} {E : Type*} [NormedAddCommGroup E]
    {f : Plane → E} {R : ℝ}
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

private theorem absorb {p q n v x y z c : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hn : 0 < n) (hv : 0 < v) (hy : 0 ≤ y) (hs : 16*q ≤ n)
    (h : n*(v*x) ≤ 8*v*y+n*(c*p*z)) :
    x/p ≤ y/(q*p)/2+c/v*z := by
  have he := mul_le_mul_of_nonneg_left h hq.le
  have hf := mul_le_mul_of_nonneg_right hs (mul_nonneg hv.le hy)
  field_simp
  apply le_of_mul_le_mul_left _ hn
  linarith only [he,hf]

/-- A weighted strip mass, including the full squared fractional
denominator, at any positive length. -/
noncomputable def weighted (B : Radii Ω) (r t : ℝ) (f : Plane → E) :=
  mass B t f/t^(2*r)

/-- The previous-scale coefficient is at most one half, leaving
an error confined to exactly one displacement annulus. -/
theorem Parameters.absorption (a : Parameters B r K N) (hr : 0 < r)
    (ht : 0 < t) (hk : K*t ≤ 1) (hf : Measurable f) (hm : Integrable (fun x => ‖f x‖^2))
    (hj : Integrable (differences r f) ((area Ω).prod (area Ω))) :
    weighted B r t f ≤ weighted B r (K*t) f/2 +
      cost B K r/size B*shell B K (K*t) r f := by
  have hK := zero_lt_one.trans a.one
  rw [weighted,weighted,Real.mul_rpow hK.le ht.le]
  exact absorb (by positivity) (by positivity) (zero_lt_one.trans_le a.count)
    (size_pos B) (mass_nonneg B _ _) a.small (a.recurrence hr ht hk hf hm hj)

/-- Geometric scales below one. -/
noncomputable def length (K : ℝ) (n : ℕ) := K⁻¹^n

/-- Exact scaling between neighboring levels. -/
theorem length_next (hk : 1 < K) (n : ℕ) : K*length K (n+1)=length K n := by
  rw [length,length,pow_succ',← mul_assoc,mul_inv_cancel₀ (zero_lt_one.trans hk).ne',one_mul]

/-- Each scale is positive and no larger than one. -/
theorem scale_bounds (hk : 1 < K) (n : ℕ) : length K n ∈ Ioc (0:ℝ) 1 := by
  have hp := zero_lt_one.trans hk
  exact ⟨pow_pos (inv_pos.mpr hp) n,
    pow_le_one₀ (inv_pos.mpr hp).le (inv_le_one_of_one_le₀ hk.le)⟩

/-- Geometric scales shrink to zero. -/
theorem lengths_limit (hk : 1 < K) : Tendsto (length K) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.mpr (zero_lt_one.trans hk)).le
    (inv_lt_one_of_one_lt₀ hk)

/-- The comparison domains in the product of the polygon with itself
are pairwise disjoint, including the boundaries between scales. -/
theorem disjoint_annuli (B : Radii Ω) (hk : 1 < K) :
    Pairwise (fun i j : ℕ => Disjoint (annulus B K (length K i))
      (annulus B K (length K j))) := by
  have h₀ := zero_lt_one.trans hk
  have h (i j : ℕ) (hi : i < j) :
      Disjoint (annulus B K (length K i)) (annulus B K (length K j)) := by
    have he : B.a*length K j ≤ B.a*length K i/K := by
      rw [mul_div_assoc,length,length,div_eq_mul_inv,← pow_succ]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (inv_pos.mpr h₀).le
        (inv_le_one_of_one_le₀ hk.le) hi) B.pos.le
    exact disjoint_left.mpr fun _ hx hy => hx.1.not_ge (hy.2.trans he)
  intro i j hne
  rcases lt_or_gt_of_ne hne with h'|h'
  · exact h i j h'
  · exact (h j i h').symm

end BoundaryStrip

end CNSAV.Domain
