import CNSAV.StripScales

/-! Interior comparison points and the annulus used to control their fractional differences. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace BoundaryStrip
variable {B : Radii Ω} {r t d s K : ℝ} {N i j : ℕ}
    {x y z : Plane}

/-- Fraction by which the i-th comparison moves toward an inner point. -/
noncomputable def amount (t : ℝ) (i : ℕ) := ((i:ℝ)+2)*t

/-- Displacement annulus for the comparison of neighboring strips. -/
def annulus (B : Radii Ω) (K d : ℝ) : Set (Plane × Plane) :=
  {p | dist p.1 p.2 ∈ Ioc (B.a*d/K) (B.a*d)}

/-- Measurability of the half-open annulus. -/
theorem annulus_measurable (B : Radii Ω) (K d : ℝ) :
    MeasurableSet (annulus B K d) :=
  measurableSet_Ioc.preimage (measurable_fst.dist measurable_snd)

/-- Interior convexity gives the full distance to any exterior point
after moving a fraction s toward the inner ball. -/
theorem interior_distance (hz : z ∈ ball B.center B.a) (hx : x ∈ Ω.region)
    (hp : 0 < s) (hs : s ≤ 1) {w : Plane} (hw : w ∉ Ω.region) :
    B.a*s ≤ dist (zoom z (1-s) x) w := by
  by_contra! h
  let p := zoom z (1-s) x
  have hi : z+s⁻¹ • (w-p) ∈ Ω.region := by
    apply B.inside
    rw [mem_ball]
    apply (dist_triangle _ z _).trans_lt
    have h₁ : dist (z+s⁻¹ • (w-p)) z < B.a := by
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (by positivity),
        inv_mul_lt_iff₀ hp,← dist_eq_norm,dist_comm,mul_comm]
      exact h
    linarith only [h₁,mem_ball.mp hz]
  have h₁ := Ω.convex hx hi (sub_nonneg.mpr hs) hp.le (sub_add_cancel _ _)
  rw [smul_add,smul_inv_smul₀ hp.ne',show (1-s) • x+(s • z+(w-p))=w by
    unfold p zoom; module] at h₁
  exact hw h₁

/-- The comparison fractions all lie in the first half of the
segment. The first point is already two strip widths inward. -/
theorem Parameters.amount_bounds (a : Parameters B r K N) (ht : 0 < t)
    (hk : K*t ≤ 1) (hi : i < N) :
    2*t ≤ amount t i ∧ amount t i ≤ ((N:ℝ)+1)*t ∧ amount t i ≤ 1/2 := by
  have h : (i:ℝ)+1 ≤ N := by exact_mod_cast hi
  unfold amount
  have he := mul_le_mul_of_nonneg_right a.large ht.le
  have hh : ((i:ℝ)+2)*t ≤ ((N:ℝ)+1)*t := mul_le_mul_of_nonneg_right (by linarith) ht.le
  exact ⟨mul_le_mul_of_nonneg_right (by simp) ht.le,hh,by linarith⟩

/-- The moved point belongs to the larger strip and lies in the
specified annulus about the original point. -/
theorem Parameters.move (a : Parameters B r K N) (ht : 0 < t) (hk : K*t ≤ 1)
    (hi : i < N) (hz : z ∈ ball B.center B.a) (hx : x ∈ strip B t) :
    zoom z (1-amount t i) x ∈ strip B (K*t) ∧
    (x,zoom z (1-amount t i) x) ∈ annulus B K (K*t) := by
  obtain ⟨h₀,h₁,h₂⟩ := a.amount_bounds ht hk hi
  obtain ⟨ho,w,hw,hd⟩ := in_strip.mp hx
  have hp : 0 < amount t i := by linarith
  have ha := B.pos
  have hK := zero_lt_one.trans a.one
  have h₃ : zoom z (1-amount t i) x ∈ Ω.region := by
    by_contra he
    have hn := interior_distance hz ho hp (by linarith) he
    rw [dist_self] at hn
    exact (mul_pos ha hp).not_ge hn
  have h₄ : dist x (zoom z (1-amount t i) x)+B.a*t ≤ B.a*(K*t) := by
    rw [dist_eq_norm,show x-zoom z (1-amount t i) x=amount t i • (x-z) by
      unfold zoom; module,norm_smul,Real.norm_of_nonneg hp.le,← dist_eq_norm]
    have hdz : dist x z ≤ B.b+B.a := (dist_triangle_right _ _ B.center).trans
      (add_le_add (mem_ball.mp (B.outside ho)).le (mem_ball.mp hz).le)
    have h₅ := mul_le_mul h₁ hdz (dist_nonneg) (by positivity)
    linarith only [h₅,mul_le_mul_of_nonneg_right a.width ht.le]
  have hu := dist_triangle (zoom z (1-amount t i) x) x w
  rw [dist_comm _ x] at hu
  refine ⟨in_strip.mpr ⟨h₃,w,hw,by linarith⟩,?_,by dsimp; linarith [mul_pos ha ht]⟩
  dsimp
  rw [show B.a*(K*t)/K=B.a*t by field_simp]
  linarith only [hu,hd,interior_distance hz ho hp (by linarith : amount t i ≤ 1) hw,
    mul_le_mul_of_nonneg_left h₀ ha.le]

end BoundaryStrip

end CNSAV.Domain
