import CNSAV.StrongPairing
import CNSAV.Kernel

/-! Variation of constants in the ambient Hilbert space, with unconditional treatment of the two projected endpoints. -/

namespace CNSAV.Spatial
open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {K L P Q : W →L[ℝ] W} {t s T C h : ℝ}
variable {x y : W} {u v F G : ℝ → W}
variable [CompleteSpace W]

/-- The convolved force is strongly measurable in the interior, as a
derivative there. No time regularity of an unprojected pressure is used. -/
theorem Motion.measurable (m : Motion K P x T u F) (p : Inverse K P)
    (a : Heat K P) (ht : t ≤ T) :
    AEStronglyMeasurable (fun s => a.E (t-s) (F s)) (volume.restrict (Ioo 0 t)) := by
  refine (aestronglyMeasurable_deriv (fun r => a.E (t-r) (u r)) _).neg.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact (congrArg Neg.neg (m.strong_derivative p a ht hs).deriv).trans (neg_neg _)

/-- The Bochner variation-of-constants formula, assuming integrability
only of the evolved force. This permits a singular velocity at time zero. -/
theorem Motion.duhamel (m : Motion K P x T u F) (p : Inverse K P)
    (a : Heat K P) (ht : t ∈ Ioc 0 T)
    (hi : IntegrableOn (fun s => a.E (t-s) (F s)) (Ioo 0 t)) :
    u t=a.E t x-∫ s in Ioo 0 t, a.E (t-s) (F s) := by
  have hc := a.backward_on p (m.cont.mono (Icc_subset_Icc_right ht.2))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1.le hc
    (fun s hs => m.strong_derivative p a ht.2 hs)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).mpr hi.neg)
  have hx : a.E t (P x)=a.E t x := by
    apply ext_inner_right ℝ
    intro y
    rw [a.symmetric p ht.1,a.symmetric p ht.1,p.orthogonal,a.projected p y ht.1]
  rw [intervalIntegral.integral_of_le ht.1.le,integral_Ioc_eq_integral_Ioo,
    integral_neg,sub_self,a.zero,m.range _ ht,sub_zero,m.initial,hx] at h
  rw [sub_eq_add_neg,h,add_sub_cancel]

/-- The difference formula in two Bochner integrals. The same discrete
unprojected load occurs in the operator difference and in the nonlinear
difference, even when the projections have different ranges. -/
theorem difference_duhamel (m : Motion K P x T u F) (n : Motion L Q x T v G)
    (p : Inverse K P) (q : Inverse L Q) (a : Heat K P) (b : Heat L Q)
    (ht : t ∈ Ioc 0 T) (hF : IntegrableOn (fun s => a.E (t-s) (F s)) (Ioo 0 t))
    (hG : ContinuousOn G (Icc 0 t)) :
    IntegrableOn (fun s => (a.E (t-s)-b.E (t-s)) (G s)) (Ioo 0 t) ∧
    IntegrableOn (fun s => a.E (t-s) (F s-G s)) (Ioo 0 t) ∧
    u t-v t=(a.E t-b.E t) x-(∫ s in Ioo 0 t, (a.E (t-s)-b.E (t-s)) (G s))-
      ∫ s in Ioo 0 t, a.E (t-s) (F s-G s) := by
  have hi : IntegrableOn (fun s => a.E (t-s) (G s)) (Ioo 0 t) :=
    (a.backward_on p hG).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hj : IntegrableOn (fun s => b.E (t-s) (G s)) (Ioo 0 t) :=
    (b.backward_on q hG).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  simp only [ContinuousLinearMap.sub_apply,map_sub]
  refine ⟨hi.sub hj,hF.sub hi,?_⟩
  rw [m.duhamel p a ht hF,n.duhamel q b ht hj,integral_sub hi hj,integral_sub hF hi]
  abel

end CNSAV.Spatial
