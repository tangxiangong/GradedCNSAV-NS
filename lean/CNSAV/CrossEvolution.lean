import CNSAV.HeatComposition
import CNSAV.StrongPairing

/-! The differentiated product of the forward and backward homogeneous Stokes operators and the two endpoint projections. -/

namespace CNSAV.Spatial
open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {K L P Q : W →L[ℝ] W} {t s a b C h : ℝ}
variable (u : Heat K P) (p : Inverse K P)
variable (v : Heat L Q) (q : Inverse L Q)
include p q

/-- The cross derivative of the forward and backward evolutions contains
the full difference of the two stationary inverses. This identity holds
in operator norm on the open time interval. -/
theorem cross_derivative (hs : s ∈ Ioo 0 t) :
    HasDerivAt (fun r => (v.E (t-r)).comp (u.E r))
      ((deriv v.E (t-s)).comp ((K-L).comp (deriv u.E s))) s := by
  have ht := sub_pos.mpr hs.2
  have h := ((v.operator_derivatives q ht).1.comp_const_sub t s).clm_comp
    (u.operator_derivatives p hs.1).1
  convert h using 1
  ext x
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.neg_apply,ContinuousLinearMap.sub_apply,map_sub,
    u.inverse_derivative p hs.1,v.derivative_inverse q ht,map_neg,sub_neg_eq_add]

/-- The two projection defects and the endpoint jump. Neither projection
is assumed to fix the range of the other one. -/
theorem cross_endpoints (ht : 0 < t) (x : W) :
    let Φ := fun s => v.E (t-s) (u.E s x)
    (u.E t-v.E t) x=
      -(ContinuousLinearMap.id ℝ W-Q) ((K-L) (deriv u.E t x))+
        (Φ t-Φ 0)-deriv v.E t ((K-L) (x-P x)) := by
  intro Φ
  have hz : K (x-P x)=0 := by rw [map_sub,p.restrict,sub_self]
  have hl (y : W) : (ContinuousLinearMap.id ℝ W-Q) (L y)=0 := by
    rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.id_apply,q.range,sub_self]
  have h₁ : (ContinuousLinearMap.id ℝ W-Q) ((K-L) (deriv u.E t x))=
      -(u.E t x-Q (u.E t x)) := by
    rw [ContinuousLinearMap.sub_apply (f := K),map_sub,hl,sub_zero,u.inverse_derivative p ht,
      map_neg,ContinuousLinearMap.sub_apply,ContinuousLinearMap.id_apply]
  have h₂ : deriv v.E t ((K-L) (x-P x))=v.E t x-v.E t (P x) := by
    rw [ContinuousLinearMap.sub_apply,hz,zero_sub,map_neg,v.derivative_inverse q ht,
      neg_neg,map_sub]
  rw [h₁,h₂]
  simp only [Φ,sub_self,sub_zero,u.zero,v.zero,ContinuousLinearMap.sub_apply]
  abel

/-- Derivative after transferring the time derivative to the backward
evolution. It is regular through the left endpoint when applied to x. -/
theorem cross_left_derivative (hs : s ∈ Ioo 0 t) (x : W) :
    HasDerivAt (fun r => v.E (t-r) (u.E r x)-deriv v.E (t-r) ((K-L) (u.E r x)))
      (deriv (deriv v.E) (t-s) ((K-L) (u.E s x))) s := by
  have h₀ := (cross_derivative u p v q hs).clm_apply (hasDerivAt_const s x)
  have h₁ := (hasDerivAt_const s (K-L)).clm_apply (u.d₁ x s hs.1)
  have h₂ := ((v.operator_derivatives q (sub_pos.mpr hs.2)).2.1.comp_const_sub t s).clm_apply h₁
  convert h₀.sub h₂ using 1
  simp only [ContinuousLinearMap.comp_apply,map_zero,add_zero,ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.zero_apply,zero_add,u.deriv_apply p hs.1]
  abel

/-- On the second half the two derivatives fall on the forward
evolution, whose time is separated from zero there. -/
theorem cross_right_derivative (hs : s ∈ Ioo 0 t) (x : W) :
    HasDerivAt (fun r => v.E (t-r) (u.E r x)+v.E (t-r) ((K-L) (deriv u.E r x)))
      (v.E (t-s) ((K-L) (deriv (deriv u.E) s x))) s := by
  have h₀ := (cross_derivative u p v q hs).clm_apply (hasDerivAt_const s x)
  have h₁ := (hasDerivAt_const s (K-L)).clm_apply
    ((u.operator_derivatives p hs.1).2.1.clm_apply (hasDerivAt_const s x))
  have h₂ := ((v.operator_derivatives q (sub_pos.mpr hs.2)).1.comp_const_sub t s).clm_apply h₁
  convert h₀.add h₂ using 1
  simp only [ContinuousLinearMap.comp_apply,map_zero,add_zero,ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.zero_apply,zero_add]
  abel

end CNSAV.Spatial
