import CNSAV.SpaceClosure

/-! Global closure on a fixed time interval directly from the nonlinear integral inequality. -/

namespace CNSAV.Spatial
open MeasureTheory Set Filter

variable {η t b T K H M : ℝ} {m e : ℝ → ℝ}

/-- The full weakly singular integral inequality with integrability
made explicit, including at the initial endpoint. -/
def Volterra (η K H : ℝ) (m e : ℝ → ℝ) (t : ℝ) :=
  IntegrableOn (fun s => feedback η t s (m s) (e s)) (Ioo 0 t) ∧
  e t ≤ K*(1+ProbabilityTheory.beta η η)*H*t^(2*η-1)+
    K*∫ s in Ioo 0 t, feedback η t s (m s) (e s)

/-- The free term survives unchanged under damping. The earlier
feedback and the later feedback together use at most half the
weighted maximum, for every finite horizon. -/
theorem Volterra.objective_le (v : Volterra η K H m e t)
    (he : 0 < η) (he' : 2*η < 1) (hK : 0 < K) (hb : 0 < b)
    (hM : 0 ≤ M) (hH : 0 ≤ H) (ht : 0 < t) (hT : t ≤ T)
    (hm : ∀ s ∈ Ioc 0 T, 0 ≤ m s ∧ m s ≤ K ∧ (s ≤ b → m s ≤ smallLevel η K))
    (sup : ∀ s ∈ Ioo 0 t, objective η (damping η K b T) e s ≤ M) :
    objective η (damping η K b T) e t ≤ K*H*(1+ProbabilityTheory.beta η η)+M/2 := by
  let w := Real.exp (-(damping η K b T*t))
  have hw : 0 < w := Real.exp_pos _
  have hw' : w ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg (choices he hK hb (ht.trans_le hT)).2.1.le ht.le))
  obtain ⟨hi,hin⟩ := integrate_envelope (H := 0) he he' hK hb hM ht hT
  have h := setIntegral_mono_on ((v.1.const_mul K).const_mul w) hi measurableSet_Ioo
    (fun s hs => by
      obtain ⟨hx,hbnd,ha⟩ := hm s ⟨hs.1,hs.2.le.trans hT⟩
      simpa only [w,envelope,mul_zero,zero_add] using
        feedback_bound he he' hK hb hM hs.1 hs.2 hT hx hbnd ha (sup s hs))
  rw [integral_const_mul,integral_const_mul] at h
  rw [mul_zero,zero_mul,zero_add] at hin
  have h₁ := (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg ht.le (1-2*η))).trans hin
  have hβ := ProbabilityTheory.beta_pos he he
  have h₂ : t^(1-2*η)*(w*(K*(1+ProbabilityTheory.beta η η)*H*t^(2*η-1))) ≤
      K*H*(1+ProbabilityTheory.beta η η) := by
    calc
      _ = w*(t^(1-2*η)*t^(2*η-1))*(K*H*(1+ProbabilityTheory.beta η η)) := by ring
      _ ≤ _ := by
        rw [cancel_weight ht,mul_one]
        exact mul_le_of_le_one_left (by positivity) hw'
  have h₃ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left v.2 hw.le)
    (Real.rpow_nonneg ht.le (1-2*η))
  change w*t^(1-2*η)*e t ≤ _
  linarith only [h₁,h₂,h₃]

/-- The spatial closure needs smallness only on (0,b]. The factor
in the conclusion is independent of every mesh-dependent error and
of the chosen observation time. -/
theorem close_volterra (he : 0 < η) (he' : 2*η < 1) (hK : 0 < K) (hb : 0 < b)
    (hH : 0 ≤ H) (hT : 0 < T) (hc : ContinuousOn e (Icc 0 T))
    (hm : ∀ s ∈ Ioc 0 T, 0 ≤ m s ∧ m s ≤ K ∧ (s ≤ b → m s ≤ smallLevel η K))
    (v : ∀ t ∈ Ioc 0 T, Volterra η K H m e t) (ht : t ∈ Ioc 0 T) :
    e t ≤ spaceCost η K b T*H*t^(2*η-1) := by
  apply close_objective he he' hK hb hH hT hc _ ht
  exact fun r hr _ hM sup => (v r hr).objective_le he he' hK hb hM hH hr.1 hr.2 hm sup

end CNSAV.Spatial
