import CNSAV.HeatOperators
import CNSAV.FieldNorms
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The three homogeneous Stokes energy tests and the integrals through both mass projections. -/

namespace CNSAV.Spatial
open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {K L P Q : W →L[ℝ] W} {t s a b C h : ℝ}
variable (u : Heat K P) (p : Inverse K P)

variable {X : Fields W}

private theorem energy_integral {m D : ℝ → ℝ} (h : a ≤ b) (hc : ContinuousOn m (Icc a b))
    (der : ∀ s ∈ Ioo a b, HasDerivAt m (-2*(D s)^2) s) :
    IntegrableOn (fun s => (D s)^2) (Ioc a b) ∧ m b+2*(∫ s in Ioc a b, (D s)^2)=m a := by
  have hd (s) (hs : s ∈ Ioo a b) : HasDerivAt (fun r => -m r/2) ((D s)^2) s := by
    convert ((der s hs).neg.div_const 2) using 1
    ring
  have hi := intervalIntegral.integrableOn_deriv_of_nonneg (hc.neg.div_const 2) hd
    (fun _ _ => sq_nonneg _)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h (hc.neg.div_const 2) hd
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le h).mpr hi)
  rw [intervalIntegral.integral_of_le h] at he
  exact ⟨hi,by rw [he]; ring⟩

private theorem energy_decreases {m D : ℝ → ℝ}
    (der : ∀ s, 0 < s → HasDerivAt m (-2*(D s)^2) s) :
    AntitoneOn m (Ioi 0) := by
  intro a ha b _ hab
  have h := energy_integral hab (m := m) (D := D)
    (fun r hr => (der r (lt_of_lt_of_le ha hr.1)).continuousAt.continuousWithinAt)
    (fun r hr => der r (lt_trans ha hr.1))
  have hn : 0 ≤ ∫ s in Ioc a b, (D s)^2 := integral_nonneg fun _ => sq_nonneg _
  linarith only [h.2,hn]

private theorem integral_end {D : ℝ → ℝ} (hm : AntitoneOn (fun s => (D s)^2) (Ioi 0))
    (ha : 0 ≤ a) (hab : a < b) (hi : IntegrableOn (fun s => (D s)^2) (Ioc a b)) :
    (b-a)*(D b)^2 ≤ ∫ s in Ioc a b, (D s)^2 := by
  have h := setIntegral_mono_on (integrableOn_const (μ := volume) (s := Ioc a b)
      (C := (D b)^2) (by simp)) hi measurableSet_Ioc
    (fun s hs => hm (lt_of_le_of_lt ha hs.1) (ha.trans_lt hab) hs.2)
  rwa [setIntegral_const,Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr hab.le),
    smul_eq_mul] at h

namespace Conforming
variable (q : Conforming X K P)
include q
omit [CompleteSpace W] in
/-- The stiffness of each trajectory is the negative mass pairing
with its derivative, also for data outside the projected space. -/
theorem dirichlet_eq (x : W) (ht : 0 < t) :
    (X.grad (u.E t x))^2= -⟪u.E t x,u.first t x⟫ := by
  have h := q.test (-u.first t x)
  rwa [map_neg,u.ode x t ht,neg_neg,inner_neg_right] at h

omit [CompleteSpace W] in
/-- Mass, stiffness and differentiated mass identities on the open
positive half-line. The two gradients are the conforming field norms. -/
theorem energy_tests (x : W) (ht : 0 < t) :
    HasDerivAt (fun s => ‖u.E s x‖^2) (-2*(X.grad (u.E t x))^2) t ∧
    HasDerivAt (fun s => (X.grad (u.E s x))^2) (-2*‖u.first t x‖^2) t ∧
    HasDerivAt (fun s => ‖u.first s x‖^2) (-2*(X.grad (u.first t x))^2) t := by
  have eq := derivative_inverse ht (u.d₁ x _ ht) (u.d₂ x _ ht) (u.ode x)
  have he := q.inverse.symmetric (u.first t x) (u.second t x)
  rw [u.ode _ _ ht,eq,inner_neg_left,inner_neg_right,real_inner_self_eq_norm_sq,neg_inj] at he
  have he' := q.test (-u.second t x)
  rw [map_neg,eq,neg_neg,inner_neg_right] at he'
  refine ⟨?_,?_,?_⟩
  · rw [q.dirichlet_eq u x ht,neg_mul_neg]
    exact (u.d₁ x _ ht).norm_sq
  · have hd := ((u.d₁ x _ ht).inner ℝ (u.d₂ x _ ht)).neg
    rw [he,real_inner_self_eq_norm_sq,← two_mul,← neg_mul] at hd
    exact hd.congr_of_eventuallyEq ((eventually_gt_nhds ht).mono fun _ hs =>
      q.dirichlet_eq u x hs)
  · rw [he',neg_mul_neg]
    exact (u.d₂ x _ ht).norm_sq

omit [CompleteSpace W] in
/-- The mass identity integrated through time zero for a rough datum
and the stiffness identity integrated on the second half. -/
theorem dissipation (x : W) (ht : 0 < t) :
    (IntegrableOn (fun s => (X.grad (u.E s x))^2) (Ioc 0 t) ∧
      ‖u.E t x‖^2+2*(∫ s in Ioc 0 t, (X.grad (u.E s x))^2)=‖P x‖^2) ∧
    (IntegrableOn (fun s => ‖u.first s x‖^2) (Ioc (t/2) t) ∧
      (X.grad (u.E t x))^2+2*(∫ s in Ioc (t/2) t, ‖u.first s x‖^2)=
        (X.grad (u.E (t/2) x))^2) := by
  constructor
  · simpa only [u.zero] using energy_integral (D := fun r => X.grad (u.E r x))
      ht.le (((u.cont x).mono Icc_subset_Ici_self).norm.pow 2)
      (fun s hs => (q.energy_tests u x hs.1).1)
  · exact energy_integral (half_lt_self ht).le
      (fun s hs => (q.energy_tests u x ((half_pos ht).trans_le hs.1)).2.1.continuousAt.continuousWithinAt)
      (fun s hs => (q.energy_tests u x ((half_pos ht).trans hs.1)).2.1)

omit [CompleteSpace W] in
/-- Monotonicity and the two dissipation integrals give the two
weighted norms with constants independent of the realization. -/
theorem weighted (x : W) (ht : 0 < t) :
    2*t*(X.grad (u.E t x))^2 ≤ ‖x‖^2 ∧ t*‖u.first t x‖ ≤ ‖x‖ := by
  have hm := energy_decreases (fun s hs => (q.energy_tests u x hs).2.1)
  have hv := energy_decreases (fun s hs => (q.energy_tests u x hs).2.2)
  have bound {r : ℝ} (hr : 0 < r) : 2*r*(X.grad (u.E r x))^2 ≤ ‖x‖^2 := by
    obtain ⟨hi,he⟩ := (q.dissipation u x hr).1
    have hl := integral_end hm le_rfl hr hi
    linarith only [he,hl,sq_nonneg ‖u.E r x‖,pow_le_pow_left₀ (norm_nonneg _) (q.inverse.mass x) 2]
  refine ⟨bound ht,(sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_⟩
  obtain ⟨hi,he⟩ := (q.dissipation u x ht).2
  have h := integral_end hv (half_pos ht).le (half_lt_self ht) hi
  rw [mul_pow]
  linarith only [mul_le_mul_of_nonneg_left h ht.le,congrArg (t*·) he,
    mul_nonneg ht.le (sq_nonneg (X.grad (u.E t x))),bound (half_pos ht)]

end Conforming

end CNSAV.Spatial
