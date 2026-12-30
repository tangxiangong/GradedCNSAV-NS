import CNSAV.CrossEvolution

/-! Strong endpoint limits and the two Bochner integrals in the transfer of the stationary Stokes estimate. -/

namespace CNSAV.Spatial
open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {K L P Q : W →L[ℝ] W} {t s a b C h : ℝ}
variable (u : Heat K P) (p : Inverse K P)
variable (v : Heat L Q) (q : Inverse L Q)
include p q

omit p [CompleteSpace W] in
private theorem backward_interval {f : ℝ → W} (hf : ContinuousOn f (Icc b t)) :
    ContinuousOn (fun r => v.E (t-r) (f r)) (Icc b t) := by
  intro r hr
  apply v.tendsto_apply q (sub_nonneg.mpr hr.2)
    ((continuous_const.sub continuous_id).continuousWithinAt) _ (hf _ hr)
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact sub_nonneg.mpr hs.2

/-- Integration on the first half, with the entire derivative on the
discrete evolution. The integrand extends strongly to time zero. -/
theorem cross_left (ht : 0 < t) (x : W) :
    let Φ := fun s => v.E (t-s) (u.E s x)
    let B := fun s => deriv v.E (t-s) ((K-L) (u.E s x))
    let F := fun s => deriv (deriv v.E) (t-s) ((K-L) (u.E s x))
    ContinuousOn F (Icc 0 (t/2)) ∧
      Φ (t/2)-Φ 0=B (t/2)-B 0+∫ s in (0:ℝ)..(t/2), F s := by
  intro Φ B F
  have ha := (half_pos ht).le
  have hb := half_lt_self ht
  have hw := (u.cont x).mono (Icc_subset_Ici_self (b := t/2))
  have hc : ContinuousOn Φ (Icc 0 (t/2)) :=
    (v.backward_on q ((u.cont x).mono Icc_subset_Ici_self)).mono (Icc_subset_Icc_right hb.le)
  have hy : ContinuousOn (fun s => (K-L) (u.E s x)) (Icc 0 (t/2)) :=
    (K-L).continuous.comp_continuousOn hw
  have h₁ : ContinuousOn (fun s => deriv v.E (t-s)) (Icc 0 (t/2)) := by
    intro s hs
    have he := (v.operator_derivatives q (sub_pos.mpr (hs.2.trans_lt hb))).2.1.continuousAt
    exact (he.comp (continuous_const.sub continuous_id).continuousAt).continuousWithinAt
  have h₂ : ContinuousOn (fun s => deriv (deriv v.E) (t-s)) (Icc 0 (t/2)) := by
    intro s hs
    have he := (v.operator_derivatives q (sub_pos.mpr (hs.2.trans_lt hb))).2.2
    exact (he.comp (continuous_const.sub continuous_id).continuousAt).continuousWithinAt
  have hh : ContinuousOn F (Icc 0 (t/2)) := h₂.clm_apply hy
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha (hc.sub (h₁.clm_apply hy))
    (fun _ hs => cross_left_derivative u p v q ⟨hs.1,hs.2.trans hb⟩ x)
    (hh.intervalIntegrable_of_Icc ha)
  refine ⟨hh,?_⟩
  change (∫ s in (0:ℝ)..(t/2), F s)=(Φ (t/2)-B (t/2))-(Φ 0-B 0) at e
  rw [e]
  abel

/-- Integration on the second half with both derivatives on the
continuous evolution. The terminal value uses the discrete projection. -/
theorem cross_right (ht : 0 < t) (x : W) :
    let Φ := fun s => v.E (t-s) (u.E s x)
    let B := fun s => v.E (t-s) ((K-L) (deriv u.E s x))
    let F := fun s => v.E (t-s) ((K-L) (deriv (deriv u.E) s x))
    ContinuousOn F (Icc (t/2) t) ∧
      Φ t-Φ (t/2)= -(B t-B (t/2))+∫ s in (t/2)..t, F s := by
  intro Φ B F
  have ha := half_pos ht
  have hb := (half_lt_self ht).le
  have hc : ContinuousOn Φ (Icc (t/2) t) :=
    (v.backward_on q ((u.cont x).mono Icc_subset_Ici_self)).mono (Icc_subset_Icc_left ha.le)
  have h₁ : ContinuousOn (deriv u.E) (Icc (t/2) t) :=
    fun s hs => (u.operator_derivatives p (ha.trans_le hs.1)).2.1.continuousAt.continuousWithinAt
  have h₂ : ContinuousOn (deriv (deriv u.E)) (Icc (t/2) t) :=
    fun s hs => (u.operator_derivatives p (ha.trans_le hs.1)).2.2.continuousWithinAt
  have hd : ContinuousOn B (Icc (t/2) t) := backward_interval v q
    ((K-L).continuous.comp_continuousOn (h₁.clm_apply continuousOn_const))
  have hh : ContinuousOn F (Icc (t/2) t) := backward_interval v q
    ((K-L).continuous.comp_continuousOn (h₂.clm_apply continuousOn_const))
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb (hc.add hd)
    (fun _ hs => cross_right_derivative u p v q ⟨ha.trans hs.1,hs.2⟩ x)
    (hh.intervalIntegrable_of_Icc hb)
  refine ⟨hh,?_⟩
  change (∫ s in (t/2)..t, F s)=(Φ t+B t)-(Φ (t/2)+B (t/2)) at e
  rw [e]
  abel

/-- Combining the two half intervals with their distinct endpoint
projections leaves four bounded boundary terms and two strong integrals. -/
theorem split_evolution (ht : 0 < t) (x : W) :
    (u.E t-v.E t) x=
      -((K-L) (deriv u.E t x))-deriv v.E t ((K-L) x)+
      deriv v.E (t/2) ((K-L) (u.E (t/2) x))+v.E (t/2) ((K-L) (deriv u.E (t/2) x))+
      (∫ s in (0:ℝ)..(t/2), deriv (deriv v.E) (t-s) ((K-L) (u.E s x)))+
      ∫ s in (t/2)..t, v.E (t-s) ((K-L) (deriv (deriv u.E) s x)) := by
  have hl := (cross_left u p v q ht x).2
  have hr := (cross_right u p v q ht x).2
  have he := cross_endpoints u p v q ht x
  dsimp only at hl hr he
  rw [show v.E (t-t) (u.E t x)-v.E (t-0) (u.E 0 x)=
    (v.E (t-t) (u.E t x)-v.E (t-t/2) (u.E (t/2) x))+
    (v.E (t-t/2) (u.E (t/2) x)-v.E (t-0) (u.E 0 x)) by abel,hr,hl] at he
  rw [he,sub_self,sub_zero,u.zero,v.zero,show t-t/2=t/2 by ring,
    ContinuousLinearMap.sub_apply (f := ContinuousLinearMap.id ℝ W),
    ContinuousLinearMap.id_apply,map_sub,map_sub]
  abel

end CNSAV.Spatial
