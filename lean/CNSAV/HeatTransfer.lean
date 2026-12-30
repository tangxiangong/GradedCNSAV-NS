import CNSAV.Heat

/-! Strongly continuous forward and backward Stokes paths. The endpoint
projections may have different ranges in the ambient mass space. -/

namespace CNSAV.Spatial
open Set Filter
open scoped RealInnerProductSpace Topology

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {K L P Q : W →L[ℝ] W} {t a s T C h : ℝ}

/-- Differentiate a time-reversed strong trajectory. -/
theorem backward_derivative {u : ℝ → W} {v : W} (h : HasDerivAt u v (t-s)) :
    HasDerivAt (fun x => u (t-x)) (-v) s := by
  simpa only [Function.comp_def,neg_smul,one_smul] using
    h.scomp s ((hasDerivAt_id' s).const_sub t)

/-- The backward trajectory starts strongly at the projected endpoint. -/
theorem Heat.backward_cont (u : Heat K P) (y : W) (t : ℝ) :
    ContinuousOn (fun s => u.E (t-s) y) (Icc 0 t) :=
  (u.cont y).comp (continuous_const.sub continuous_id).continuousOn
    (fun _ hs => sub_nonneg.mpr hs.2)

/-- The derivative cross terms cancel for the same symmetric inverse. -/
theorem Inverse.cancel (q : Inverse K P) {x y v w : W}
    (hx : K v= -x) (hy : K w= -y) : ⟪x,w⟫=⟪v,y⟫ := by
  have h := q.symmetric v w
  rwa [hx,hy,inner_neg_left,inner_neg_right,neg_inj] at h

/-- Self-adjointness follows by pairing the two paths, without an
assumption on the solution operator at positive time. -/
theorem Heat.symmetric (u : Heat K P) (q : Inverse K P) (ht : 0 < t) (x y : W) :
    ⟪u.E t x,y⟫=⟪x,u.E t y⟫ := by
  let v := fun s => ⟪u.E s x,u.E (t-s) y⟫
  have hc : ContinuousOn v (Icc 0 t) :=
    ((u.cont x).mono Icc_subset_Ici_self).inner (𝕜 := ℝ) (u.backward_cont y t)
  have hd (s) (hs : s ∈ Ioo 0 t) : HasDerivAt v 0 s := by
    have hr := sub_pos.mpr hs.2
    have h := (u.d₁ x s hs.1).inner ℝ (backward_derivative (u.d₁ y _ hr))
    rw [inner_neg_right,q.cancel (u.ode x s hs.1) (u.ode y _ hr),neg_add_cancel] at h
    exact h
  obtain ⟨s,_,hs⟩ := exists_hasDerivAt_eq_slope v (fun _ => 0) ht hc hd
  have h := (eq_div_iff ht.ne' |>.mp (by simpa only [sub_zero] using hs) :
    (0:ℝ)*t=v t-v 0)
  rw [zero_mul,eq_comm,sub_eq_zero] at h
  simp only [v,sub_self,sub_zero,u.zero,← q.orthogonal (u.E t x),q.orthogonal x,
    u.projected q _ ht] at h
  exact h

/-- Build the full path data for the two integrations by parts.
All derivative bounds follow from the inverse equation. -/
noncomputable def heatPaths (u : Heat K P) (v : Heat L Q) (p : Inverse K P)
    (q : Inverse L Q) (ht : 0 < t) (x y : W) : StokesTransfer.Paths K L t 64 x y where
  u s := u.E s x
  w s := v.E (t-s) y
  du s := u.first s x
  dw s := -v.first (t-s) y
  ddu s := u.second s x
  ddw s := v.second (t-s) y
  left := by rw [u.zero,p.restrict]
  right := by rw [sub_self,v.zero,q.restrict]
  uc := (u.cont x).mono Icc_subset_Ici_self
  wc := v.backward_cont y t
  duc := fun s hs => (u.d₂ x s ((half_pos ht).trans_le hs.1)).continuousAt.continuousWithinAt
  dwc := fun s hs => (backward_derivative (t := t) (s := s)
    (v.d₂ y (t-s) (by linarith [hs.2]))).neg.continuousAt.continuousWithinAt
  deriv s hs := ⟨u.d₁ x s hs.1,backward_derivative (v.d₁ y (t-s) (sub_pos.mpr hs.2))⟩
  derivU s hs := u.d₂ x s ((half_pos ht).trans hs.1)
  derivW s hs := by
    have h := (backward_derivative (t := t) (s := s)
      (v.d₂ y (t-s) (by linarith [hs.2]))).neg
    rwa [neg_neg] at h
  forward s hs := u.ode x s hs.1
  backward s hs := by rw [map_neg,v.ode _ _ (sub_pos.mpr hs.2),neg_neg]
  contraction s hs := ⟨u.mass p x hs.1,v.mass q y (sub_nonneg.mpr hs.2)⟩
  smoothU s hs := u.half p x ht hs.1
  smoothW s hs := by rw [norm_neg]; exact v.half q y ht (by linarith [hs.2])

/-- Transfer a stationary estimate to the projected homogeneous
evolutions, including the contraction bound at very small times. -/
theorem heat_difference (u : Heat K P) (v : Heat L Q) (p : Inverse K P)
    (q : Inverse L Q) (ht : 0 < t) (hC : 0 ≤ C) (stationary : ‖K-L‖ ≤ C*h^2) :
    ‖u.E t-v.E t‖ ≤ min 2 (320*C*h^2/t) := by
  apply le_min
  · apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro x
    rw [ContinuousLinearMap.sub_apply,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (u.mass p x ht.le) (v.mass q x ht.le))
  · have h₁ : (5:ℝ)*64=320 := by norm_num
    rw [← h₁]
    apply StokesTransfer.evolution_error _ ht (by norm_num) hC q.symmetric stationary
    intro x y
    refine ⟨heatPaths u v p q ht x y,?_⟩
    simp only [heatPaths,sub_zero,ContinuousLinearMap.sub_apply,inner_sub_left,
      v.symmetric q ht]

end CNSAV.Spatial
