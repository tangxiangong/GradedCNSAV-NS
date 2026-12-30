import CNSAV.ReferencePatch
import CNSAV.Startup

/-! Conversion of spatial bounds into estimates on the Galerkin curve.
The combined seminorm consists of the two supremum norms and the gradient. -/

namespace CNSAV.Paper
open Set MeasureTheory LocalLoad
open scoped RealInnerProductSpace

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Bounds used before the fractional norm is introduced. The first two
product estimates follow by transferring the derivative to the test,
while the third uses the mass projection directly. -/
structure VelocityEstimates (J : H ≃L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] V)
    (Z : Seminorm ℝ V) (K : ℝ) : Prop where
  /-- The fixed coefficient can be enlarged to one. -/
  one : 1 ≤ K
  /-- The Dirichlet norm is a summand of Z. -/
  grad : ∀ v, ‖J.symm v‖ ≤ Z v
  /-- Discrete Agmon estimate for the velocity and its RT projection. -/
  agmon : ∀ v, (Z v)^2 ≤ K*‖v‖*‖stokesOperator J v‖
  /-- Projected advecting field in the supremum norm. -/
  left : ∀ v w, negativeNorm J (B v w) ≤ Z v*‖w‖
  /-- Transported velocity in the supremum norm. -/
  right : ∀ v w, negativeNorm J (B v w) ≤ ‖v‖*Z w
  /-- Projected convection in the mass norm. -/
  mass : ∀ v w, ‖B v w‖ ≤ Z v*‖J.symm w‖
  /-- Weak product estimate in squared form. -/
  weak : ∀ v w, negativeNorm J (B v w)^2 ≤
    Real.sqrt K*‖v‖*‖J.symm v‖*‖w‖*‖J.symm w‖

variable {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {u₀ : V} {u : ℝ → V}
    {K C R b s : ℝ} {Z : Seminorm ℝ V} {t : ℕ → ℝ} {n cut : ℕ}

namespace VelocityEstimates
variable (p : VelocityEstimates J B Z K)
include p

/-- Both product inequalities required for the arbitrary-order induction. -/
theorem products : Flow.Products J B K := by
  have hK := zero_le_one.trans p.one
  refine ⟨hK,?_,?_⟩
  · intro a b v
    have h := pow_le_pow_left₀ (abs_nonneg _) (pairing J (B a b) v) 2
    rw [sq_abs,mul_pow] at h
    have e := h.trans (mul_le_mul_of_nonneg_right (p.weak a b) (sq_nonneg _))
    have hh := pow_le_pow_left₀ (sq_nonneg _) e 2
    simp only [mul_pow,Real.sq_sqrt hK] at hh
    exact (show ⟪B a b,v⟫^4 = (⟪B a b,v⟫^2)^2 by ring).le.trans hh
  · intro a b
    have h := pow_le_pow_left₀ (norm_nonneg _) (p.mass a b) 2
    rw [mul_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_right (p.agmon a) (sq_nonneg _))

/-- The mass and Stokes components of a scaled vector control the
combined supremum and gradient norms, including the RT field. -/
theorem scaled {v : V} (hb : 0 ≤ b) (h : Scaled J b v C) :
    Real.sqrt b*Z v ≤ K*C := by
  have hK := p.one
  have hK₀ := zero_le_one.trans hK
  have hc := (norm_nonneg _).trans h.mass
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt hb,mul_pow]
  have m := mul_le_mul h.mass h.image (by positivity) hc
  have m' := mul_le_mul_of_nonneg_left m hK₀
  have m'' := mul_le_mul_of_nonneg_right (show K ≤ K^2 by nlinarith) (sq_nonneg C)
  linarith only [m',m'',mul_le_mul_of_nonneg_left (p.agmon v) hb]

/-- Quadratic convection of a fluctuation inherits two powers of the
local ratio simultaneously in the negative and mass norms. -/
theorem square {v : V} (hb : 0 ≤ b) (h : Scaled J b v C) :
    Real.sqrt b*negativeNorm J (B v v) ≤ K*C^2 ∧ b*‖B v v‖ ≤ K*C^2 := by
  have hK := zero_le_one.trans p.one
  have hc := (norm_nonneg _).trans h.mass
  have hl := p.scaled hb h
  constructor
  · have h₁ := mul_le_mul hl h.mass (norm_nonneg _) (by positivity)
    linarith only [h₁,mul_le_mul_of_nonneg_left (p.left v v) (Real.sqrt_nonneg b)]
  · have h₂ := mul_le_mul hl h.grad (by positivity) (by positivity)
    rw [mul_mul_mul_comm,Real.mul_self_sqrt hb] at h₂
    linarith only [h₂,mul_le_mul_of_nonneg_left (p.mass v v) hb]

variable (f : Flow J B u₀ u) (init : ‖u₀‖^2 ≤ R)
include f init

/-- Consequences of the smoothing estimate for the solution itself. -/
theorem reference (hs : 0 < s) :
    Scaled J s (u s) (Flow.pointCap 2 K R) ∧
    Real.sqrt s*Z (u s) ≤ K*Flow.pointCap 2 K R := by
  obtain ⟨_,m,g,a⟩ := f.pointwise p.products init 2 (by decide : 0 ≤ 2) hs
  have h : Scaled J s (u s) (Flow.pointCap 2 K R) := by
    simpa using (show Scaled J s (iteratedDeriv 0 u s) (Flow.pointCap 2 K R) from
      ⟨by simpa using m,by simpa using g,by simpa using a⟩)
  exact ⟨h,p.scaled hs.le h⟩

/-- The weak time derivative has an integrable one-half power singularity. -/
theorem dual_derivative (hs : 0 < s) :
    let C := Flow.pointCap 2 K R
    negativeNorm J (-stokesOperator J (u s)-B (u s) (u s)) ≤ (C+K*C^2)/Real.sqrt s := by
  intro C
  obtain ⟨h,_⟩ := p.reference f init hs
  have hw := (p.square hs.le h).1
  have hA := negative_stiffness J (u s)
  have neg : negativeNorm J (-stokesOperator J (u s)) = negativeNorm J (stokesOperator J (u s)) :=
    by rw [negativeNorm,map_neg,norm_neg]; rfl
  have h₁ := negative_sub J (-stokesOperator J (u s)) (B (u s) (u s))
  rw [neg] at h₁
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hs)]
  unfold C
  linarith only [hw,h.grad,mul_le_mul_of_nonneg_left h₁ (Real.sqrt_nonneg s),
    mul_le_mul_of_nonneg_left hA (Real.sqrt_nonneg s)]

/-- Integrate from the true initial time without a bound on the initial
gradient or the norm of the inverse identification. -/
theorem initial_increment (hs : 0 ≤ s) :
    let C := Flow.pointCap 2 K R
    negativeNorm J (u s-u₀) ≤ 2*(C+K*C^2)*Real.sqrt s := by
  have h := ((stokesOperator J).continuous.comp f.cont).neg.sub
    ((B.continuous.comp f.cont).clm_apply f.cont)
  rw [← f.initial]
  exact Startup.reference_increment J u (fun x => -stokesOperator J (u x)-B (u x) (u x))
    hs (fun x _ => f.ode x) (h.intervalIntegrable _ _) (fun _ hx => p.dual_derivative f init hx.1)

end VelocityEstimates
end CNSAV.Paper
