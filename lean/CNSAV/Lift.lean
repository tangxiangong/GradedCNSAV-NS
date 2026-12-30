import CNSAV.Projection
import CNSAV.Normalized

/-! Continuous lifting of the discrete velocity by a stationary Stokes solve
with the full mass force. In particular the discrete Stokes image is never
identified with a continuously solenoidal force. -/

namespace CNSAV.FEM
open Spatial
open scoped RealInnerProductSpace

variable {W M Q H V : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {X : Fields W} {K P : W →L[ℝ] W} {J : H ≃L[ℝ] V} {ι : V →ₗᵢ[ℝ] W}
    {C A h : ℝ}
variable {F : Forms X P M Q} {E : Pair F J ι}
variable {z : W} {π q : Q} {w : V}
variable {Y : Pressures Q} (a : Elliptic F Y K A) (m : MeshEstimates E Y h A)
variable [CompleteSpace H] [CompleteSpace V]

/-- The force is the positive discrete Stokes image in the ambient
space. The continuous inverse performs its own Helmholtz projection. -/
noncomputable def lifting (K : W →L[ℝ] W) (J : H ≃L[ℝ] V) (ι : V →ₗᵢ[ℝ] W) :
    V →L[ℝ] W := K.comp (ι.toContinuousLinearMap.comp (stokesOperator J))

/-- Constant for lifting the mass and gradient estimates. -/
noncomputable def gapCost (A : ℝ) := ritzCost A*A

/-- Coefficient for the lower endpoint of the lifting operator. -/
noncomputable def liftCost (A : ℝ) := 1+gapCost A*A

/-- Positivity of the lifting constants. -/
theorem gapCost_pos (ha : 0 < A) : 0 < gapCost A := mul_pos (ritzCost_pos ha) ha

include a

/-- Regularity and exact solenoidality of the continuous lift. -/
theorem lift_strong (v : V) :
    lifting K J ι v ∈ X.reg ∧ P (lifting K J ι v)=lifting K J ι v ∧
    X.hess (lifting K J ι v) ≤ A*‖stokesOperator J v‖ := by
  refine ⟨a.domain _,a.inverse.range _,?_⟩
  exact ((a.continuous le_rfl).regularity (ι (stokesOperator J v))).trans_eq (by rw [ι.norm_map])

variable [CompleteSpace W] [CompleteSpace Q] [FiniteDimensional ℝ V]
include m

/-- L² and gradient error of the continuous lift against the original
discrete velocity. -/
theorem lift_error (v : V) :
    ‖lifting K J ι v-ι v‖+h*X.grad (lifting K J ι v-ι v) ≤ gapCost A*h^2*‖stokesOperator J v‖ := by
  have hs := stationary a m (ι (stokesOperator J v))
  rw [solve_unique J ι _ v (project_embed ι _).symm,ι.norm_map] at hs
  exact hs

/-- Pointwise control of the gradient error of the lift. -/
theorem lift_gradient (v : V) :
    X.grad (lifting K J ι v-ι v) ≤ gapCost A*h*‖stokesOperator J v‖ := by
  apply le_of_mul_le_mul_left _ m.pos
  linarith only [lift_error a m v,norm_nonneg (lifting K J ι v-ι v)]

/-- The lift is uniformly bounded at the lower endpoint of the
first-order interpolation couple. -/
theorem lift_first (v : V) : X.grad (lifting K J ι v) ≤ liftCost A*‖J.symm v‖ := by
  have ha := zero_lt_one.trans_le a.one
  have hz := (lift_strong (ι := ι) (J := J) a v).1
  have h := X.grad_add _ (X.dir.sub_mem (X.regular hz) (E.conforming v)) _ (E.conforming v)
  rw [sub_add_cancel,E.grad] at h
  unfold liftCost
  linarith only [h,lift_gradient a m v,mul_le_mul_of_nonneg_left (m.image ha.le v)
    (gapCost_pos ha).le]

/-- The lift also approximates the input to first order in mass in
terms of only its gradient. -/
theorem lift_mass (v : V) : ‖lifting K J ι v-ι v‖ ≤ gapCost A*A*h*‖J.symm v‖ := by
  have ha := zero_lt_one.trans_le a.one
  have he := (le_add_of_nonneg_right (mul_nonneg m.pos.le (X.grad_nonneg _))).trans
    (lift_error a m v)
  linarith only [he,mul_le_mul_of_nonneg_left (m.image ha.le v)
    (mul_nonneg (gapCost_pos ha).le m.pos.le)]

omit [CompleteSpace W] [CompleteSpace Q]

/-- The image bound before passing to spectral norms. The square
root is exactly the K functional at order one and length h. -/
theorem stiffness_at_h (v : V) :
    h*‖stokesOperator J v‖ ≤ (A+1)*Real.sqrt (Scale.ksq J 1 h v) := by
  have ha := zero_le_one.trans a.one
  have ht := m.pos
  let w := Scale.minimizer J h v
  have h₁ : ‖J.symm (v-w)‖^2+(h*‖stokesOperator J w‖)^2=
      Scale.ksq J 1 h v := by
    rw [← Scale.attained,Scale.trial,Scale.power_one,one_add_one_eq_two,Scale.power_two,mul_pow]
  have h₂ : ‖J.symm (v-w)‖ ≤ Real.sqrt (Scale.ksq J 1 h v) :=
    Real.le_sqrt_of_sq_le ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq h₁)
  have h₃ : h*‖stokesOperator J w‖ ≤ Real.sqrt (Scale.ksq J 1 h v) :=
    Real.le_sqrt_of_sq_le ((le_add_of_nonneg_left (sq_nonneg _)).trans_eq h₁)
  have h₄ := (m.image ha (v-w)).trans (mul_le_mul_of_nonneg_left h₂ ha)
  have h₅ := norm_add_le (stokesOperator J (v-w)) (stokesOperator J w)
  rw [← map_add,sub_add_cancel] at h₅
  linarith only [h₃,h₄,mul_le_mul_of_nonneg_left h₅ ht.le]

omit a in
/-- Reweight the same K value at the actual mesh length. The
right side is the unnormalized spectral power used for interpolation. -/
theorem scaled_key {r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) (v : V) :
    h^(-r)*Real.sqrt (Scale.ksq J 1 h v) ≤ ‖Scale.power J (1+r) v‖ := by
  have ht := m.pos
  have h₁ := Scale.ksq_upper J 1 v hr ht
  rw [← mul_pow] at h₁
  rw [Real.rpow_neg ht.le,inv_mul_le_iff₀ (Real.rpow_pos_of_pos ht _)]
  exact Real.sqrt_le_iff.mpr ⟨by positivity,h₁⟩

/-- Estimate scaled stiffness through the value of the minimizing
decomposition, followed by its spectral bound. -/
theorem fractional_inverse {r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) (v : V) :
    h^(1-r)*‖stokesOperator J v‖ ≤ (A+1)*‖Scale.power J (1+r) v‖ := by
  have ha := zero_le_one.trans a.one
  have ht := m.pos
  rw [sub_eq_add_neg,add_comm,Real.rpow_add ht,Real.rpow_one,mul_assoc]
  apply (mul_le_mul_of_nonneg_left (stiffness_at_h a m v) (by positivity : 0 ≤ h^(-r))).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (scaled_key m hr v) (by positivity)

end CNSAV.FEM
