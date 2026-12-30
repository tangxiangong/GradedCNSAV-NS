import CNSAV.Heat

/-! Identification and semigroup law of the homogeneous evolution with projected initial value. -/

namespace CNSAV.Spatial
open Set Filter
open scoped RealInnerProductSpace Topology

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {K L P G : W →L[ℝ] W} {a t s δ C h : ℝ} {m n j : ℕ}

/-- A continuous path starting at the projected datum and solving the
inverse equation on the interior agrees with the homogeneous evolution
at the other endpoint. No derivative at time zero is required. -/
theorem Heat.compare (u : Heat K P) (q : Inverse K P) {x : W}
    {f g : ℝ → W} (ht : 0 ≤ t) (h₀ : f 0=P x) (hc : ContinuousOn f (Icc 0 t))
    (hd : ∀ s ∈ Ioo 0 t, HasDerivAt f (g s) s)
    (he : ∀ s ∈ Ioo 0 t, K (g s)= -f s) : f t=u.E t x := by
  rcases ht.eq_or_lt with rfl|ht
  · rw [u.zero,h₀]
  let w s := f s-u.E s x
  let v s := g s-u.first s x
  have hw : ContinuousOn w (Icc 0 t) :=
    hc.sub ((u.cont _).mono Icc_subset_Ici_self)
  have hl (s) (hs : s ∈ Ioo 0 t) : HasDerivAt w (v s) s :=
    (hd s hs).sub (u.d₁ x _ hs.1)
  obtain ⟨s,hs,hm⟩ := exists_hasDerivAt_eq_slope (fun r => ‖w r‖^2)
    (fun r => 2*⟪w r,v r⟫) ht (hw.norm.pow 2) (fun r h => (hl r h).norm_sq)
  have ha : K (v s)= -w s := by
    rw [show v s=g s-u.first s x from rfl,map_sub,he s hs,u.ode x s hs.1,
      ← neg_sub_neg]
    simp [w]
  have hp := q.positive (v s)
  rw [ha,inner_neg_left] at hp
  have hz : w 0=0 := by simp [w,h₀,u.zero]
  rw [hz,norm_zero,zero_pow (by decide : 2 ≠ 0),sub_zero,sub_zero,
    eq_div_iff ht.ne'] at hm
  apply sub_eq_zero.mp
  change w t=0
  apply norm_le_zero_iff.mp
  nlinarith only [hm,mul_nonpos_of_nonpos_of_nonneg (neg_nonneg.mp hp) ht.le]

/-- Uniqueness as an operator at every nonnegative time. Negative
arguments and auxiliary derivative data at zero are immaterial. -/
theorem Heat.unique (u v : Heat K P) (q : Inverse K P) (ht : 0 ≤ t) :
    u.E t=v.E t := by
  ext x
  exact v.compare q (g := fun s => u.first s x) ht (by rw [u.zero])
    ((u.cont _).mono Icc_subset_Ici_self) (fun _ h => u.d₁ _ _ h.1)
    (fun _ h => u.ode _ _ h.1)

/-- The evolution composes on the full mass space, with the
projection acting as the identity at either time-zero endpoint. -/
theorem Heat.semigroup (u : Heat K P) (q : Inverse K P) (ha : 0 ≤ a) (ht : 0 ≤ t) :
    u.E (a+t)=(u.E t).comp (u.E a) := by
  ext x
  apply u.compare q (f := fun s => u.E (a+s) x) (g := fun s => u.first (a+s) x)
    (x := u.E a x) ht
  · rw [add_zero]
    rcases ha.eq_or_lt with rfl|ha
    · rw [u.zero,q.project]
    exact (u.projected q _ ha).symm
  · exact (u.cont x).comp (continuous_const.add continuous_id).continuousOn
      (fun _ h => add_nonneg ha h.1)
  · intro s hs
    simpa only [Function.comp_def,one_smul] using
      (u.d₁ x (a+s) (add_pos_of_nonneg_of_pos ha hs.1)).scomp s
        ((hasDerivAt_id' s).const_add a)
  · exact fun s hs => u.ode x _ (add_pos_of_nonneg_of_pos ha hs.1)

/-- The generator also takes values in the projected subspace.
This follows by differentiating the equation for the inverse. -/
theorem Heat.first_projected (u : Heat K P) (q : Inverse K P) (x : W) (ht : 0 < t) :
    P (u.first t x)=u.first t x := by
  have h := q.range (u.second t x)
  rwa [derivative_inverse ht (u.d₁ x t ht) (u.d₂ x t ht) (u.ode x),map_neg,neg_inj] at h

end CNSAV.Spatial
