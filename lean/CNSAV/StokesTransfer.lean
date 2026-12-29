import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Transfer the error of the stationary Stokes inverses to positive
times. The two projected spaces can differ. Only strong continuity of
each trajectory is used at its rough endpoint. -/
namespace CNSAV.StokesTransfer
open Set
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A forward trajectory u(s) = E(s)f and a backward trajectory
w(s) = E_h(t-s)g, with the individual smoothing bounds on the halves
where their time arguments are bounded below by t/2. K and L are
the projected continuous and discrete inverse Stokes operators. -/
structure Paths (K L : V →L[ℝ] V) (t C : ℝ) (f g : V) where
  /-- Forward solution. -/
  u : ℝ → V
  /-- Backward solution. -/
  w : ℝ → V
  /-- First derivative of the forward solution in the path parameter. -/
  du : ℝ → V
  /-- First derivative of the backward solution in the path parameter. -/
  dw : ℝ → V
  /-- Second forward derivative. -/
  ddu : ℝ → V
  /-- Second backward derivative. -/
  ddw : ℝ → V
  /-- Projecting the initial value leaves its inverse image unchanged. -/
  left : K (u 0)=K f
  /-- The same property holds for the other projection at the right end. -/
  right : L (w t)=L g
  /-- Strong continuity of the forward solution. -/
  uc : ContinuousOn u (Icc 0 t)
  /-- Strong continuity of the backward solution. -/
  wc : ContinuousOn w (Icc 0 t)
  /-- The forward derivative is continuous away from zero. -/
  duc : ContinuousOn du (Icc (t/2) t)
  /-- The backward derivative is continuous away from its initial instant. -/
  dwc : ContinuousOn dw (Icc 0 (t/2))
  /-- The two evolutions are differentiable in the interior. -/
  deriv : ∀ s ∈ Ioo 0 t, HasDerivAt u (du s) s ∧ HasDerivAt w (dw s) s
  /-- Second derivative in the regular half of the forward evolution. -/
  derivU : ∀ s ∈ Ioo (t/2) t, HasDerivAt du (ddu s) s
  /-- Second derivative in the regular half of the backward evolution. -/
  derivW : ∀ s ∈ Ioo 0 (t/2), HasDerivAt dw (ddw s) s
  /-- Continuous homogeneous Stokes equation in inverse form. -/
  forward : ∀ s ∈ Ioc 0 t, K (du s) = -u s
  /-- Backward discrete Stokes equation with reversed time. -/
  backward : ∀ s ∈ Ico 0 t, L (dw s) = w s
  /-- Separate mass bounds on both trajectories. -/
  contraction : ∀ s ∈ Icc 0 t, ‖u s‖ ≤ ‖f‖ ∧ ‖w s‖ ≤ ‖g‖
  /-- Weighted forward smoothing on the second half. -/
  smoothU : ∀ s ∈ Icc (t/2) t, t*‖du s‖ ≤ C*‖f‖ ∧ t^2*‖ddu s‖ ≤ C*‖f‖
  /-- Weighted backward smoothing on the first half. -/
  smoothW : ∀ s ∈ Icc 0 (t/2), t*‖dw s‖ ≤ C*‖g‖ ∧ t^2*‖ddw s‖ ≤ C*‖g‖

variable {K L : V →L[ℝ] V} {t C : ℝ} {f g : V}

private theorem apply_deriv (D : V →L[ℝ] V) {v : ℝ → V} {x : V} {s : ℝ}
    (h : HasDerivAt v x s) : HasDerivAt (fun y => D (v y)) (D x) s := by
  simpa using (hasDerivAt_const s D).clm_apply h

private theorem half_bound (h : 0 < t) {a b M : ℝ} (width : b-a=t/2)
    (v dv : ℝ → ℝ) (cont : ContinuousOn v (Icc a b))
    (deriv : ∀ s ∈ Ioo a b, HasDerivAt v (dv s) s)
    (smooth : ∀ s ∈ Ioo a b, t^2*|dv s| ≤ M) :
    t*|v b-v a| ≤ M/2 := by
  have hab : a < b := by linarith
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope v dv hab cont deriv
  have he' := (eq_div_iff (sub_pos.mpr hab).ne').mp he
  rw [← he',width,abs_mul,abs_of_pos (show 0 < t/2 by positivity)]
  linarith only [smooth s hs]

private theorem pair_bound (D : V →L[ℝ] V) {r a b : ℝ} (hr : 0 ≤ r)
    (x y : V) (bound : r*(‖x‖*‖y‖) ≤ a*b) :
    r*|⟪D x,y⟫| ≤ ‖D‖*a*b := by
  have h := (abs_real_inner_le_norm (D x) y).trans
    (mul_le_mul_of_nonneg_right (D.le_opNorm x) (norm_nonneg _))
  linarith only [mul_le_mul_of_nonneg_left h hr,
    mul_le_mul_of_nonneg_left bound (norm_nonneg D)]

/-- The two derivatives of the product cancel after insertion of the
inverse difference. No commutation of the two projections is used. -/
theorem pairing_identity (p : Paths K L t C f g)
    (symm : ∀ x y, ⟪L x,y⟫=⟪x,L y⟫) {s : ℝ} (hs : s ∈ Ioo 0 t) :
    ⟪p.u s,p.dw s⟫+⟪p.du s,p.w s⟫+⟪(K-L) (p.du s),p.dw s⟫=0 := by
  rw [ContinuousLinearMap.sub_apply,inner_sub_left,p.forward _ ⟨hs.1,hs.2.le⟩,
    inner_neg_left,symm,p.backward _ ⟨hs.1.le,hs.2⟩]
  ring

/-- The two unprojected endpoint pairings after inserting the stationary
inverses. Keep both errors since neither projection contains the other. -/
theorem endpoints (p : Paths K L t C f g) (ht : 0 < t)
    (symm : ∀ x y, ⟪L x,y⟫=⟪x,L y⟫) :
    (⟪p.u 0,p.w 0⟫+⟪(K-L) (p.u 0),p.dw 0⟫=⟪f,p.w 0⟫+⟪(K-L) f,p.dw 0⟫) ∧
    (⟪p.u t,p.w t⟫+⟪(K-L) (p.du t),p.w t⟫=⟪p.u t,g⟫+⟪(K-L) (p.du t),g⟫) := by
  constructor
  · simp only [ContinuousLinearMap.sub_apply,inner_sub_left,p.left,symm,
      p.backward _ (left_mem_Ico.mpr ht)]
    ring
  · simp only [ContinuousLinearMap.sub_apply,inner_sub_left,p.forward _ (right_mem_Ioc.mpr ht),
      inner_neg_left,symm,p.right]
    ring

/-- On the first half of the integration interval, differentiate the
backward trajectory twice. Its Stokes time is at least t/2 there. -/
theorem left_half (p : Paths K L t C f g) (ht : 0 < t)
    (symm : ∀ x y, ⟪L x,y⟫=⟪x,L y⟫) :
    let F := fun s => ⟪p.u s,p.w s⟫+⟪(K-L) (p.u s),p.dw s⟫
    t*|F (t/2)-F 0| ≤ ‖K-L‖*(C*‖f‖)*‖g‖/2 := by
  intro F
  have half : t/2 < t := by linarith
  have sub : Icc 0 (t/2) ⊆ Icc 0 t := Icc_subset_Icc le_rfl half.le
  apply half_bound ht (by ring : t/2-0=t/2) F (fun s => ⟪(K-L) (p.u s),p.ddw s⟫)
  · exact ((p.uc.mono sub).inner (𝕜 := ℝ) (p.wc.mono sub)).add
      (((K-L).continuous.comp_continuousOn (p.uc.mono sub)).inner (𝕜 := ℝ) p.dwc)
  · intro s hs
    have hst : s ∈ Ioo 0 t := ⟨hs.1,hs.2.trans half⟩
    obtain ⟨hu,hw⟩ := p.deriv s hst
    have h := (hu.inner ℝ hw).add ((apply_deriv (K-L) hu).inner ℝ (p.derivW s hs))
    have he := pairing_identity p symm hst
    rw [show ⟪p.u s,p.dw s⟫+⟪p.du s,p.w s⟫+
        (⟪(K-L) (p.u s),p.ddw s⟫+⟪(K-L) (p.du s),p.dw s⟫)=
        ⟪(K-L) (p.u s),p.ddw s⟫ by linarith only [he]] at h
    exact h
  · intro s hs
    have hm := (p.contraction s (sub (Ioo_subset_Icc_self hs))).1
    have hd := (p.smoothW s (Ioo_subset_Icc_self hs)).2
    apply pair_bound _ (sq_nonneg t)
    have hb := mul_le_mul hm hd (mul_nonneg (sq_nonneg t) (norm_nonneg _)) (norm_nonneg _)
    linarith only [hb]

/-- The roles of the two evolutions are reversed on the second half. -/
theorem right_half (p : Paths K L t C f g) (ht : 0 < t)
    (symm : ∀ x y, ⟪L x,y⟫=⟪x,L y⟫) :
    let G := fun s => ⟪p.u s,p.w s⟫+⟪(K-L) (p.du s),p.w s⟫
    t*|G t-G (t/2)| ≤ ‖K-L‖*(C*‖f‖)*‖g‖/2 := by
  intro G
  have half : 0 < t/2 := by positivity
  have sub : Icc (t/2) t ⊆ Icc 0 t := Icc_subset_Icc half.le le_rfl
  apply half_bound ht (by ring : t-t/2=t/2) G (fun s => ⟪(K-L) (p.ddu s),p.w s⟫)
  · exact ((p.uc.mono sub).inner (𝕜 := ℝ) (p.wc.mono sub)).add
      (((K-L).continuous.comp_continuousOn p.duc).inner (𝕜 := ℝ) (p.wc.mono sub))
  · intro s hs
    have hst : s ∈ Ioo 0 t := ⟨half.trans hs.1,hs.2⟩
    obtain ⟨hu,hw⟩ := p.deriv s hst
    have h := (hu.inner ℝ hw).add ((apply_deriv (K-L) (p.derivU s hs)).inner ℝ hw)
    have he := pairing_identity p symm hst
    rw [show ⟪p.u s,p.dw s⟫+⟪p.du s,p.w s⟫+
        (⟪(K-L) (p.du s),p.dw s⟫+⟪(K-L) (p.ddu s),p.w s⟫)=
        ⟪(K-L) (p.ddu s),p.w s⟫ by linarith only [he]] at h
    exact h
  · intro s hs
    have hm := (p.contraction s (sub (Ioo_subset_Icc_self hs))).2
    have hd := (p.smoothU s (Ioo_subset_Icc_self hs)).2
    apply pair_bound _ (sq_nonneg t)
    rw [← mul_assoc]
    exact mul_le_mul hd hm (norm_nonneg _) ((mul_nonneg (sq_nonneg t) (norm_nonneg _)).trans hd)

private theorem two_sides {t x M : ℝ} (ht : 0 < t) (h : t * |x| ≤ M) :
    -M ≤ t*x ∧ t*x ≤ M := by
  rw [← abs_of_pos ht,← abs_mul] at h
  exact abs_le.mp h

/-- Bilinear estimate for any pair of initial fields. The two initial
projections only have to preserve their respective inverse images. -/
theorem transfer_pair (p : Paths K L t C f g) (ht : 0 < t)
    (symm : ∀ x y, ⟪L x,y⟫=⟪x,L y⟫) :
    t * |⟪p.u t,g⟫-⟪f,p.w 0⟫| ≤ 5*C*‖K-L‖*‖f‖*‖g‖ := by
  have mid : 0 ≤ t/2 := by positivity
  have last : t/2 ≤ t := by linarith
  have half := p.contraction (t/2) ⟨mid,last⟩
  have h₁ (s : ℝ) (h : s ∈ Icc 0 (t/2)) (v : V) (hv : ‖v‖ ≤ ‖f‖) :
      t * |⟪(K-L) v,p.dw s⟫| ≤ ‖K-L‖*(C*‖f‖)*‖g‖ := by
    apply pair_bound _ ht.le
    have hprod := mul_le_mul hv (p.smoothW s h).1
      (mul_nonneg ht.le (norm_nonneg _)) (norm_nonneg _)
    linarith only [hprod]
  have h₂ (s : ℝ) (h : s ∈ Icc (t/2) t) (v : V) (hv : ‖v‖ ≤ ‖g‖) :
      t * |⟪(K-L) (p.du s),v⟫| ≤ ‖K-L‖*(C*‖f‖)*‖g‖ := by
    apply pair_bound _ ht.le
    rw [← mul_assoc]
    have hu := (p.smoothU s h).1
    exact mul_le_mul hu hv (norm_nonneg _) ((mul_nonneg ht.le (norm_nonneg _)).trans hu)
  obtain ⟨lf,rg⟩ := endpoints p ht symm
  have lf' := congrArg (t*·) lf
  have rg' := congrArg (t*·) rg
  have f₀ := two_sides ht (h₁ _ (left_mem_Icc.mpr mid) f le_rfl)
  have g₀ := two_sides ht (h₂ _ (right_mem_Icc.mpr last) g le_rfl)
  have fm := two_sides ht (h₁ _ (right_mem_Icc.mpr mid) _ half.1)
  have gm := two_sides ht (h₂ _ (left_mem_Icc.mpr last) _ half.2)
  have hleft := two_sides ht (left_half p ht symm)
  have hright := two_sides ht (right_half p ht symm)
  conv_lhs => lhs; rw [← abs_of_pos ht]
  rw [← abs_mul,abs_le]
  constructor <;> linarith only [lf',rg',f₀.1,f₀.2,g₀.1,g₀.2,fm.1,fm.2,
    gm.1,gm.2,hleft.1,hleft.2,hright.1,hright.2]

/-- Operator norm estimate for D = E(t) − E_h(t). The path data
supply the two homogeneous evolutions and their independent smoothing.
The only spatial error input is the stationary inverse estimate. -/
theorem evolution_error (D : V →L[ℝ] V) {h R : ℝ} (ht : 0 < t)
    (hC : 0 ≤ C) (hR : 0 ≤ R) (symm : ∀ x y, ⟪L x,y⟫=⟪x,L y⟫)
    (stationary : ‖K-L‖ ≤ R*h^2)
    (paths : ∀ f g, ∃ p : Paths K L t C f g, ⟪D f,g⟫=⟪p.u t,g⟫-⟪f,p.w 0⟫) :
    ‖D‖ ≤ 5*C*R*h^2/t := by
  apply D.opNorm_le_bound (by positivity)
  intro f
  by_cases hz : D f=0
  · rw [hz,norm_zero]
    positivity
  obtain ⟨p,hp⟩ := paths f (D f)
  have bound := transfer_pair p ht symm
  rw [← hp,real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _)] at bound
  have stat := mul_le_mul_of_nonneg_left stationary
    (show 0 ≤ 5*C*‖f‖*‖D f‖ by positivity)
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply (le_div_iff₀ ht).mpr
  linarith only [bound,stat]

end CNSAV.StokesTransfer
