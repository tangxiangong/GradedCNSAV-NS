import CNSAV.HeatDissipation
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! Differentiating the semigroup law in each factor and bounding the resulting operators uniformly. -/

namespace CNSAV.Spatial
open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {K L P Q : W →L[ℝ] W} {t s a b C h : ℝ}
variable (u : Heat K P) (p : Inverse K P)

include p

/-- Differentiating the second time argument in the semigroup law. -/
theorem Heat.derivative_add (ha : 0 ≤ a) (hb : 0 < b) :
    deriv u.E (a+b)=(deriv u.E b).comp (u.E a) := by
  have h := (u.operator_derivatives p (add_pos_of_nonneg_of_pos ha hb)).1.comp_const_add a b
  have h' := (u.operator_derivatives p hb).1.clm_comp (hasDerivAt_const b (u.E a))
  rw [ContinuousLinearMap.comp_zero,add_zero] at h'
  exact h.unique (h'.congr_of_eventuallyEq
    ((eventually_gt_nhds hb).mono fun _ hs => u.semigroup p ha hs.le))

/-- Differentiating once in each time argument gives the product of
the first derivatives in operator norm. -/
theorem Heat.second_add (ha : 0 < a) (hb : 0 < b) :
    deriv (deriv u.E) (a+b)=(deriv u.E b).comp (deriv u.E a) := by
  have h := (u.operator_derivatives p (add_pos ha hb)).2.1.comp_add_const a b
  have h' := (hasDerivAt_const a (deriv u.E b)).clm_comp (u.operator_derivatives p ha).1
  rw [ContinuousLinearMap.zero_comp,zero_add] at h'
  exact h.unique (h'.congr_of_eventuallyEq
    ((eventually_gt_nhds ha).mono fun _ hs => u.derivative_add p hs.le hb))

/-- The midpoint factorization used for the second Stokes derivative. -/
theorem Heat.second_half (ht : 0 < t) :
    deriv (deriv u.E) t=(deriv u.E (t/2)).comp (deriv u.E (t/2)) := by
  simpa only [add_halves] using u.second_add p (half_pos ht) (half_pos ht)

omit p in
/-- Uniform bounds for the mass operator and its first two derivatives
for either conforming realization. These constants use only the two
dissipation integrals and the semigroup identity. -/
theorem Conforming.operator_bounds {X : Fields W} (q : Conforming X K P) (ht : 0 < t) :
    ‖u.E t‖ ≤ 1 ∧ ‖deriv u.E t‖ ≤ 1/t ∧ ‖deriv (deriv u.E) t‖ ≤ 4/t^2 := by
  have h₁ {s : ℝ} (hs : 0 < s) : ‖deriv u.E s‖ ≤ 1/s := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    rw [u.deriv_apply q.inverse hs,one_div,le_inv_mul_iff₀ hs]
    exact (q.weighted u x hs).2
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => ?_),h₁ ht,?_⟩
  · rw [one_mul]
    exact u.mass q.inverse x ht.le
  · rw [u.second_half q.inverse ht]
    have hh := h₁ (half_pos ht)
    apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
    exact (mul_self_le_mul_self (norm_nonneg _) hh).trans_eq (by field_simp; ring)

end CNSAV.Spatial
