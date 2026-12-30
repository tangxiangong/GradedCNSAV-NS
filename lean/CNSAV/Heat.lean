import CNSAV.StokesTransfer
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Homogeneous evolutions in the ambient mass space. The estimates
of this file apply to every strong solution. HeatExistence constructs
one by convergence of coercive regularizations. -/

namespace CNSAV.Spatial
open Set Filter
open scoped RealInnerProductSpace Topology

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {K L P Q : W →L[ℝ] W} {t a s T C h : ℝ}

/-- Orthogonal projection and positive inverse on its range, extended
by zero on the orthogonal complement. -/
structure Inverse (K P : W →L[ℝ] W) : Prop where
  /-- Orthogonality of the initial projection. -/
  orthogonal : ∀ x y, ⟪P x,y⟫=⟪x,P y⟫
  /-- Idempotence of the initial projection. -/
  project : ∀ x, P (P x)=P x
  /-- The inverse is self-adjoint. -/
  symmetric : ∀ x y, ⟪K x,y⟫=⟪x,K y⟫
  /-- The inverse quadratic form is nonnegative. -/
  positive : ∀ x, 0 ≤ ⟪K x,x⟫
  /-- The inverse depends only on the projected forcing. -/
  restrict : ∀ x, K (P x)=K x
  /-- No additional null space is allowed. -/
  kernel : ∀ x, K x=0 → P x=0

/-- A homogeneous trajectory differentiable three times at positive
times. The differential equation is written using the bounded inverse. -/
structure Heat (K P : W →L[ℝ] W) where
  /-- Solution operator at time t for an ambient load. -/
  E : ℝ → W →L[ℝ] W
  /-- Strong derivative at a positive time. -/
  first : ℝ → W → W
  /-- Second strong derivative at a positive time. -/
  second : ℝ → W → W
  /-- Initial value is the orthogonal projection. -/
  zero : E 0=P
  /-- Strong continuity, including the rough endpoint. -/
  cont : ∀ f, ContinuousOn (fun s => E s f) (Ici 0)
  /-- Strong first derivative. -/
  d₁ : ∀ f s, 0 < s → HasDerivAt (fun x => E x f) (first s f) s
  /-- Strong second derivative. -/
  d₂ : ∀ f s, 0 < s → HasDerivAt (fun x => first x f) (second s f) s
  /-- Differentiability of the second derivative. -/
  d₃ : ∀ f s, 0 < s → DifferentiableAt ℝ (fun x => second x f) s
  /-- Linear homogeneous equation. -/
  ode : ∀ f s, 0 < s → K (first s f)= -E s f

/-- Contractivity of an orthogonal projection. -/
theorem Inverse.mass (q : Inverse K P) (x : W) : ‖P x‖ ≤ ‖x‖ := by
  have h := real_inner_le_norm x (P x)
  rw [← q.project x,← q.orthogonal,q.project,real_inner_self_eq_norm_sq] at h
  nlinarith only [h,norm_nonneg (P x),norm_nonneg x]

/-- The range of the inverse lies in the projected subspace. -/
theorem Inverse.range (q : Inverse K P) (x : W) : P (K x)=K x := by
  apply ext_inner_right ℝ
  intro y
  rw [q.orthogonal,q.symmetric,q.symmetric,q.restrict]

/-- Differentiate the bounded inverse form of the heat equation on
the open time interval. -/
theorem derivative_inverse {u v : ℝ → W} {w : W} (ht : 0 < t)
    (du : HasDerivAt u (v t) t) (dv : HasDerivAt v w t)
    (eq : ∀ s, 0 < s → K (v s)= -u s) : K w= -v t := by
  have h : HasDerivAt (fun s => K (v s)) (K w) t := by
    simpa using (hasDerivAt_const t K).clm_apply dv
  exact h.unique (du.neg.congr_of_eventuallyEq
    ((eventually_gt_nhds ht).mono (fun s hs => eq s hs)))

private theorem decrease {u v : ℝ → W} (ha : a < t)
    (hc : ContinuousOn u (Icc a t)) (hd : ∀ s ∈ Ioo a t, HasDerivAt u (v s) s)
    (sign : ∀ s ∈ Ioo a t, ⟪u s,v s⟫ ≤ 0) : ‖u t‖ ≤ ‖u a‖ := by
  obtain ⟨s,hs,h⟩ := exists_hasDerivAt_eq_slope (fun x => ‖u x‖^2)
    (fun x => 2*⟪u x,v x⟫) ha (hc.norm.pow 2) (fun x hx => (hd x hx).norm_sq)
  have h₁ := (eq_div_iff (sub_pos.mpr ha).ne').mp h
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  linarith only [h₁,mul_nonpos_of_nonpos_of_nonneg (sign s hs) (sub_nonneg.mpr ha.le)]

private theorem sign (q : Inverse K P) {v x : W} (h : K v= -x) : ⟪x,v⟫ ≤ 0 := by
  have he := q.positive v
  rw [h,inner_neg_left] at he
  exact neg_nonneg.mp he

/-- A time-weighted test avoiding all derivatives at zero. Apply the
mass test to u(s)-(s-a)u'(s) on the positive interval [a,t]. -/
theorem Inverse.smooth (q : Inverse K P) {u v w : ℝ → W}
    (ha : 0 < a) (hat : a < t) (du : ∀ s, 0 < s → HasDerivAt u (v s) s)
    (dv : ∀ s, 0 < s → HasDerivAt v (w s) s)
    (eq : ∀ s, 0 < s → K (v s)= -u s) :
    (t-a)*‖v t‖ ≤ ‖u a‖ := by
  let z := fun s => u s-(s-a) • v s
  have hd (s : ℝ) (hs : 0 < s) : HasDerivAt z (-((s-a) • w s)) s := by
    have h := (du s hs).sub (((hasDerivAt_id' s).sub_const a).smul (dv s hs))
    simpa only [one_smul,sub_add_cancel_right,sub_add_cancel_left,sub_add_eq_sub_sub,
      sub_self,zero_sub] using h
  have hz : ‖z t‖ ≤ ‖z a‖ := by
    apply decrease (v := fun s => -((s-a) • w s)) hat
      (fun s hs => (hd s (ha.trans_le hs.1)).continuousAt.continuousWithinAt)
      (fun s hs => hd s (ha.trans hs.1))
    intro s hs
    have hp := ha.trans hs.1
    have hh := derivative_inverse hp (du s hp) (dv s hp) eq
    have he := q.symmetric (v s) (w s)
    rw [eq s hp,hh,inner_neg_left,inner_neg_right,real_inner_self_eq_norm_sq] at he
    change ⟪u s-(s-a) • v s,-((s-a) • w s)⟫ ≤ 0
    rw [inner_neg_right,real_inner_smul_right,inner_sub_left,real_inner_smul_left]
    exact neg_nonpos.mpr (mul_nonneg (sub_nonneg.mpr hs.1.le) (sub_nonneg.mpr
      ((mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs.1.le) (sign q hh)).trans
        (by linarith only [he,sq_nonneg ‖v s‖]))))
  simp only [z,sub_self,zero_smul,sub_zero] at hz
  apply (sq_le_sq₀ (mul_nonneg (sub_nonneg.mpr hat.le) (norm_nonneg _)) (norm_nonneg _)).mp
  have h := pow_le_pow_left₀ (norm_nonneg _) hz 2
  rw [norm_sub_sq_real,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hat.le),
    real_inner_smul_right] at h
  linarith only [h,sq_nonneg ‖u t‖,
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hat.le) (sign q (eq t (ha.trans hat)))]

variable (q : Inverse K P) (u : Heat K P)
include q u

/-- The time-zero projection and the dissipative equation yield
contractivity on the entire ambient space. -/
theorem Heat.mass (x : W) (ht : 0 ≤ t) : ‖u.E t x‖ ≤ ‖x‖ := by
  rcases ht.eq_or_lt with he|he
  · rw [← he,u.zero]; exact q.mass x
  have h := decrease (u := fun s => u.E s x) (v := fun s => u.first s x) he
    ((u.cont x).mono Icc_subset_Ici_self) (fun s hs => u.d₁ x s hs.1)
    (fun s hs => sign q (u.ode x s hs.1))
  simp only [u.zero] at h
  exact h.trans (q.mass x)

/-- The derivative decays with one inverse power of positive time. -/
theorem Heat.smoothing (x : W) (ht : 0 < t) :
    t*‖u.first t x‖ ≤ 2*‖x‖ := by
  have h := q.smooth (half_pos ht) (half_lt_self ht) (u.d₁ x) (u.d₂ x) (u.ode x)
  linarith only [h,u.mass q x (half_pos ht).le]

/-- Apply the same real-variable estimate to the differentiated
homogeneous equation for the second derivative. -/
theorem Heat.smoothing₂ (x : W) (ht : 0 < t) :
    t^2*‖u.second t x‖ ≤ 16*‖x‖ := by
  have h := q.smooth (w := fun s => deriv (fun y => u.second y x) s)
    (half_pos ht) (half_lt_self ht) (u.d₂ x) (fun s hs => (u.d₃ x s hs).hasDerivAt)
    (fun s hs => derivative_inverse hs (u.d₁ x s hs) (u.d₂ x s hs) (u.ode x))
  linarith only [mul_le_mul_of_nonneg_left h ht.le,u.smoothing q x (half_pos ht),norm_nonneg x]

/-- Uniform constants on a half interval with time at least t/2. -/
theorem Heat.half (x : W) (ht : 0 < t) (hs : t/2 ≤ s) :
    t*‖u.first s x‖ ≤ 64*‖x‖ ∧ t^2*‖u.second s x‖ ≤ 64*‖x‖ := by
  have hp := (half_pos ht).trans_le hs
  exact ⟨by linarith only [mul_le_mul_of_nonneg_right hs (norm_nonneg (u.first s x)),
    u.smoothing q x hp,norm_nonneg x],by
      linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (half_pos ht).le hs 2)
        (norm_nonneg (u.second s x)),u.smoothing₂ q x hp]⟩

/-- The homogeneous solution is fixed by the orthogonal projection. -/
theorem Heat.projected (x : W) (ht : 0 < t) : P (u.E t x)=u.E t x := by
  have h := q.range (u.first t x)
  rwa [u.ode x t ht,map_neg,neg_inj] at h

end CNSAV.Spatial
