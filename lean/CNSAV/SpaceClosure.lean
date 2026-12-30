import CNSAV.Volterra

/-! A real supremum argument for spatial convergence at arbitrary
fixed time. The comparison pairing is constructed separately from the
two evolution equations and the stationary Stokes estimate. -/

namespace CNSAV.Spatial
open MeasureTheory Set Filter
open scoped RealInnerProductSpace

variable {η ε t s b T h K C R Λ δ M A B : ℝ}

/-- The weighted integral of the envelope uses at most half of the
weighted supremum. No smallness of T is required. -/
theorem integrate_envelope {H : ℝ} (he : 0 < η) (he' : 2*η < 1) (hK : 0 < K)
    (hb : 0 < b) (hM : 0 ≤ M) (ht : 0 < t) (hT : t ≤ T) :
    IntegrableOn (envelope η K b T H M t) (Ioo 0 t) ∧
    t^(1-2*η)*(∫ s in Ioo 0 t, envelope η K b T H M t s) ≤
      K*H*ProbabilityTheory.beta η η+M/2 := by
  obtain ⟨_,hL,h₁,h₂⟩ := choices he hK hb (ht.trans_le hT)
  obtain ⟨hf,heq⟩ := beta_integral he ht
  obtain ⟨hg,hbnd⟩ := damped_integral he hL ht
  have hf' := hf.const_mul (K*H+K*smallLevel η K*M)
  have hg' := hg.const_mul (K^2*b^(η-1)*M)
  refine ⟨hf'.add hg',?_⟩
  unfold envelope
  rw [integral_add hf' hg',integral_const_mul,integral_const_mul,heq,mul_add]
  have h₃ : t^(1-2*η)*((K*H+K*smallLevel η K*M)*(t^(2*η-1)*ProbabilityTheory.beta η η)) =
      K*H*ProbabilityTheory.beta η η+M/4 := by
    calc
      _ = t^(1-2*η)*t^(2*η-1)*(K*H*ProbabilityTheory.beta η η+
          (K*smallLevel η K*ProbabilityTheory.beta η η)*M) := by ring
      _ = _ := by rw [cancel_weight ht,h₁]; ring
  have ht' := Real.rpow_le_rpow ht.le hT (sub_nonneg.mpr he'.le)
  have h₄ := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbnd
    (by positivity : 0 ≤ K^2*b^(η-1)*M)) (Real.rpow_nonneg ht.le (1-2*η))).trans
    (mul_le_mul_of_nonneg_right ht' (by positivity))
  have eq : T^(1-2*η)*(K^2*b^(η-1)*M*((1/damping η K b T)^η*Real.Gamma η)) = M/4 := by
    unfold largeCost at h₂
    linarith only [congrArg (fun x => x*M) h₂]
  rw [h₃]
  linarith only [h₄.trans_eq eq]

/-- A test of the two mild solutions on the interval from zero to t.
The endpoint norm is obtained by testing against a unit vector in
the error direction. -/
def ComparisonTrace (η K H : ℝ) (m e : ℝ → ℝ) (t : ℝ) : Prop :=
  ∃ v : ℝ → ℝ, ContinuousOn v (Icc 0 t) ∧ v t=e t ∧ |v 0| ≤ K*H*t^(2*η-1) ∧
    ∀ s ∈ Ioo 0 t, ∃ d : ℝ, HasDerivAt v d s ∧
      |d| ≤ K*H*betaKernel η t s+K*feedback η t s (m s) (e s)

/-- Weighted error at a single observation time. -/
noncomputable def objective (η Λ : ℝ) (e : ℝ → ℝ) (t : ℝ) :=
  Real.exp (-(Λ*t))*t^(1-2*η)*e t

variable {m e : ℝ → ℝ} {H : ℝ}

/-- Integrate the damped trace when M bounds the weighted error on
the past interval. The proof works on the open derivative interval. -/
theorem trace_estimate (he : 0 < η) (he' : 2*η < 1) (hK : 0 < K) (hb : 0 < b)
    (hM : 0 ≤ M) (hH : 0 ≤ H) (ht : 0 < t) (hT : t ≤ T)
    (hm : ∀ s ∈ Ioc 0 T, 0 ≤ m s ∧ m s ≤ K ∧ (s ≤ b → m s ≤ smallLevel η K))
    (sup : ∀ s ∈ Ioo 0 t, objective η (damping η K b T) e s ≤ M)
    (tr : ComparisonTrace η K H m e t) :
    objective η (damping η K b T) e t ≤ K*H*(1+ProbabilityTheory.beta η η)+M/2 := by
  let L := damping η K b T
  let w := Real.exp (-(L*t))
  have hw : 0 < w := Real.exp_pos _
  have hw' : w ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg (choices he hK hb (ht.trans_le hT)).2.1.le ht.le))
  obtain ⟨v,hc,hv,h₀,hd⟩ := tr
  obtain ⟨hi,hi'⟩ := integrate_envelope (H := H) he he' hK hb hM ht hT
  have h₁ : |w*v t-w*v 0| ≤ ∫ s in Ioo 0 t, envelope η K b T H M t s := by
    apply interior_estimate (v := fun s => w*v s) ht (continuousOn_const.mul hc) hi
    intro s hs
    obtain ⟨d,hder,hbound⟩ := hd s hs
    obtain ⟨hx,hu,ha⟩ := hm s ⟨hs.1,hs.2.le.trans hT⟩
    exact ⟨w*d,hder.const_mul w,envelope_bound he he' hK hb hM hH
      hs.1 hs.2 hT hx hu ha (sup s hs) hbound⟩
  rw [hv] at h₁
  have h₂ : w*v 0 ≤ K*H*t^(2*η-1) :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) hw.le).trans
      ((mul_le_of_le_one_left (abs_nonneg _) hw').trans h₀)
  have h₃ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h₁)
    (Real.rpow_nonneg ht.le (1-2*η))
  have h₄ := mul_le_mul_of_nonneg_left h₂ (Real.rpow_nonneg ht.le (1-2*η))
  rw [mul_left_comm _ (K*H),cancel_weight ht,mul_one] at h₄
  change w*t^(1-2*η)*e t ≤ _
  linarith only [h₃,h₄,hi']

/-- Shared maximum argument for the directly integrated inequality and
the scalar backward tests. The one-time estimate must hold for every
nonnegative upper bound on the preceding weighted errors. -/
theorem close_objective (he : 0 < η) (he' : 2*η < 1) (hK : 0 < K) (hb : 0 < b)
    (hH : 0 ≤ H) (hT : 0 < T) (hc : ContinuousOn e (Icc 0 T))
    (bound : ∀ r ∈ Ioc 0 T, ∀ M : ℝ, 0 ≤ M →
      (∀ s ∈ Ioo 0 r, objective η (damping η K b T) e s ≤ M) →
      objective η (damping η K b T) e r ≤ K*H*(1+ProbabilityTheory.beta η η)+M/2)
    (ht : t ∈ Ioc 0 T) : e t ≤ spaceCost η K b T*H*t^(2*η-1) := by
  let L := damping η K b T
  have hL : 0 < L := (choices he hK hb hT).2.1
  let f := objective η L e
  have hx : 0 < 1-2*η := sub_pos.mpr he'
  have h₀ : f 0 = 0 := by simp [f,objective,Real.zero_rpow hx.ne']
  have hf : ContinuousOn f (Icc 0 T) := by
    have ha : Continuous (fun x : ℝ => Real.exp (-(L*x))) := by fun_prop
    have hw : Continuous (fun x : ℝ => x^(1-2*η)) :=
      continuous_id.rpow_const (fun x => Or.inr hx.le)
    exact (ha.mul hw).continuousOn.mul hc
  obtain ⟨r,hr,hs⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT.le) hf
  have hM : 0 ≤ f r := h₀.ge.trans (hs (left_mem_Icc.mpr hT.le))
  have hcap : f r ≤ 2*K*(1+ProbabilityTheory.beta η η)*H := by
    rcases eq_or_lt_of_le hr.1 with h|h
    · have hβ := ProbabilityTheory.beta_pos he he
      rw [← h,h₀]
      positivity
    have hbound := bound r ⟨h,hr.2⟩ (f r) hM
      (fun s hs' => hs (show s ∈ Icc 0 T from ⟨hs'.1.le,hs'.2.le.trans hr.2⟩))
    change f r ≤ _ at hbound
    linarith only [hbound]
  have hβ := ProbabilityTheory.beta_pos he he
  have hsz := ht.1
  have hh := (mul_le_mul_of_nonneg_left ((hs (Ioc_subset_Icc_self ht)).trans hcap)
    (Real.exp_pos (L*t)).le).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hL.le)) (by positivity))
  have h₁ := mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hsz.le (2*η-1))
  have h₂ : Real.exp (L*t)*f t*t^(2*η-1)=e t := by
    unfold f objective
    calc
      _ = (Real.exp (L*t)*Real.exp (-(L*t)))*(t^(1-2*η)*t^(2*η-1))*e t := by ring
      _ = _ := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero,cancel_weight hsz,one_mul,one_mul]
  rw [h₂] at h₁
  exact h₁.trans_eq (by unfold spaceCost L; ring)

/-- Uniform nonlinear spatial estimate at an arbitrary finite horizon,
given the family of backward pairings. The supremum is attained on
the closed interval since the weight vanishes at its initial point. -/
theorem close_traces (he : 0 < η) (he' : 2*η < 1) (hK : 0 < K) (hb : 0 < b)
    (hH : 0 ≤ H) (hT : 0 < T) (hc : ContinuousOn e (Icc 0 T))
    (hm : ∀ s ∈ Ioc 0 T, 0 ≤ m s ∧ m s ≤ K ∧ (s ≤ b → m s ≤ smallLevel η K))
    (tr : ∀ t ∈ Ioc 0 T, ComparisonTrace η K H m e t) (ht : t ∈ Ioc 0 T) :
    e t ≤ spaceCost η K b T*H*t^(2*η-1) := by
  apply close_objective he he' hK hb hH hT hc _ ht
  exact fun r hr _ hM sup => trace_estimate he he' hK hb hM hH hr.1 hr.2 hm sup (tr r hr)

end CNSAV.Spatial
