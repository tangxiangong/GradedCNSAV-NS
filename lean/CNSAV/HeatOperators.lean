import CNSAV.HeatExistence
import CNSAV.Semigroup

/-! Operator norm differentiation of the projected Stokes evolution at positive times by the regularized equations. -/

namespace CNSAV.Spatial
open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {K L P Q : W →L[ℝ] W} {t s a b C h : ℝ}
variable (u : Heat K P) (p : Inverse K P)

namespace Heat
include p

private theorem limit_derivative (r : Shifts K P) (ht : 0 < t) :
    HasDerivAt u.E ((r.limit 1 t).comp P) t := by
  have h := (r.differentiates 0 ht).clm_comp (hasDerivAt_const t P)
  simp only [ContinuousLinearMap.comp_zero,add_zero] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds ht] with s hs
  rw [u.unique r.heat p hs.le]
  exact if_pos hs

/-- Two operator derivatives on the positive half-line. Only strong
continuity is needed at time zero. -/
theorem operator_derivatives (ht : 0 < t) :
    HasDerivAt u.E (deriv u.E t) t ∧
    HasDerivAt (deriv u.E) (deriv (deriv u.E) t) t ∧
    ContinuousAt (deriv (deriv u.E)) t := by
  obtain ⟨r⟩ := p.shifts
  have dd {s : ℝ} (hs : 0 < s) : HasDerivAt (deriv u.E) ((r.limit 2 s).comp P) s := by
    have h := (r.differentiates 1 hs).clm_comp (hasDerivAt_const s P)
    simp only [ContinuousLinearMap.comp_zero,add_zero] at h
    exact h.congr_of_eventuallyEq ((eventually_gt_nhds hs).mono fun a ha =>
      (u.limit_derivative p r ha).deriv)
  refine ⟨(u.limit_derivative p r ht).differentiableAt.hasDerivAt,
    (dd ht).differentiableAt.hasDerivAt,?_⟩
  have hc := ((r.differentiates 2 ht).clm_comp (hasDerivAt_const t P)).continuousAt
  exact hc.congr ((eventually_gt_nhds ht).mono fun a ha => (dd ha).deriv.symm)

/-- The derivative in the space of bounded operators evaluates to the
strong first derivative of the solution for every mass datum. -/
theorem deriv_apply (ht : 0 < t) (x : W) : deriv u.E t x=u.first t x := by
  have h := (u.operator_derivatives p ht).1.clm_apply (hasDerivAt_const t x)
  rw [map_zero,add_zero] at h
  exact h.unique (u.d₁ x t ht)

/-- The same evaluation identity for the second derivative. -/
theorem second_apply (ht : 0 < t) (x : W) : deriv (deriv u.E) t x=u.second t x := by
  have h := (u.operator_derivatives p ht).2.1.clm_apply (hasDerivAt_const t x)
  rw [map_zero,add_zero] at h
  exact h.unique ((u.d₂ x t ht).congr_of_eventuallyEq
    ((eventually_gt_nhds ht).mono fun a ha => u.deriv_apply p ha x))

/-- The first derivative times the inverse on the left is the
negative evolution, with the original load projected only at zero. -/
theorem inverse_derivative (ht : 0 < t) (x : W) : K (deriv u.E t x)= -u.E t x := by
  rw [u.deriv_apply p ht,u.ode _ t ht]

/-- Symmetry of the first operator derivative follows by differentiating
the symmetric forward and backward pairing. -/
theorem derivative_symmetric (ht : 0 < t) (x y : W) :
    ⟪deriv u.E t x,y⟫=⟪x,deriv u.E t y⟫ := by
  rw [u.deriv_apply p ht,u.deriv_apply p ht]
  have ha := (u.d₁ x t ht).inner ℝ (hasDerivAt_const t y)
  have hb := (hasDerivAt_const t x).inner ℝ (u.d₁ y t ht)
  rw [inner_zero_right,zero_add] at ha
  rw [inner_zero_left,add_zero] at hb
  exact ha.unique (hb.congr_of_eventuallyEq
    ((eventually_gt_nhds ht).mono fun s hs => u.symmetric p hs x y))

/-- Reversing the two factors gives the second inverse identity. -/
theorem derivative_inverse (ht : 0 < t) (x : W) : deriv u.E t (K x)= -u.E t x := by
  apply ext_inner_right ℝ
  intro y
  rw [u.derivative_symmetric p ht,p.symmetric,u.inverse_derivative p ht,
    inner_neg_right,inner_neg_left,u.symmetric p ht]

end Heat

end CNSAV.Spatial
