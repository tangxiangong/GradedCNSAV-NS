import CNSAV.BackwardTest

/-! Strong differentiation of the backward Stokes operator on a moving argument. -/

namespace CNSAV.Spatial
open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {K L P Q : W →L[ℝ] W} {t s T C h : ℝ}
variable {x y : W} {u v F G : ℝ → W}

/-- Joint strong continuity follows from pointwise continuity and a
uniform contraction bound, including at the time-zero projection. -/
theorem Heat.tendsto_apply (a : Heat K P) (p : Inverse K P) {ι : Type*} {l : Filter ι}
    {r : ι → ℝ} {f : ι → W} (hs : 0 ≤ s) (hr : Tendsto r l (𝓝 s))
    (he : ∀ᶠ i in l, 0 ≤ r i) (hf : Tendsto f l (𝓝 x)) :
    Tendsto (fun i => a.E (r i) (f i)) l (𝓝 (a.E s x)) := by
  have hz : Tendsto (fun i => a.E (r i) (f i-x)) l (𝓝 0) :=
    squeeze_zero_norm' (he.mono (fun i hi => a.mass p _ hi))
      (by simpa using (hf.sub_const x).norm)
  have hc := ((a.cont x) s hs).tendsto.comp
    (show Tendsto r l (𝓝[Ici 0] s) from tendsto_nhdsWithin_iff.mpr ⟨hr,he⟩)
  simpa only [Function.comp_def,map_sub,sub_add_cancel,zero_add] using hz.add hc

/-- Backward evolution with a continuous moving argument on a compact
time interval. At the right endpoint only the forcing is projected. -/
theorem Heat.backward_on (a : Heat K P) (p : Inverse K P)
    (hu : ContinuousOn u (Icc 0 t)) :
    ContinuousOn (fun r => a.E (t-r) (u r)) (Icc 0 t) := by
  intro s hs
  apply a.tendsto_apply p (sub_nonneg.mpr hs.2)
    ((continuous_const.sub continuous_id).continuousWithinAt) _ (hu _ hs)
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact sub_nonneg.mpr hr.2

/-- A strong product rule. The first difference quotient holds the
velocity fixed, so no derivative in operator norm is needed. -/
theorem Heat.backward_moving (a : Heat K P) (p : Inverse K P)
    (hu : HasDerivAt u x s) (hst : s < t) :
    HasDerivAt (fun r => a.E (t-r) (u r))
      (-a.first (t-s) (u s)+a.E (t-s) x) s := by
  have ht := sub_pos.mpr hst
  have h₁ := hasDerivAt_iff_tendsto_slope.mp (backward_derivative (t := t) (s := s)
    (a.d₁ (u s) _ ht))
  have he : ∀ᶠ r in 𝓝[≠] s, 0 ≤ t-r :=
    ((eventually_lt_nhds hst).filter_mono nhdsWithin_le_nhds).mono
      fun r h => sub_nonneg.mpr h.le
  have h₂ := a.tendsto_apply p ht.le
    ((continuous_const.sub continuous_id).continuousWithinAt) he
    (hasDerivAt_iff_tendsto_slope.mp hu)
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine (h₁.add h₂).congr' (Eventually.of_forall fun r => ?_)
  simp only [slope_def_module,map_smul,map_sub,id_eq,← smul_add]
  rw [show a.E (t-r) (u s)-a.E (t-s) (u s)+(a.E (t-r) (u r)-a.E (t-r) (u s)) =
    a.E (t-r) (u r)-a.E (t-s) (u s) by abel]

/-- Backward differentiation in the mass space. The scalar
cancellation determines the derivative in every test direction. -/
theorem Motion.strong_derivative (m : Motion K P x T u F) (p : Inverse K P)
    (a : Heat K P) (ht : t ≤ T) (hs : s ∈ Ioo 0 t) :
    HasDerivAt (fun r => a.E (t-r) (u r)) (-a.E (t-s) (F s)) s := by
  obtain ⟨y,hy,_⟩ := m.equation s ⟨hs.1,hs.2.trans_le ht⟩
  have h := a.backward_moving p hy hs.2
  convert h using 1
  apply ext_inner_right ℝ
  intro z
  have hd := h.inner ℝ (hasDerivAt_const s z)
  rw [inner_zero_right,zero_add] at hd
  rw [inner_neg_left,a.symmetric p (sub_pos.mpr hs.2)]
  exact (m.pair_derivative p a ht hs z).unique (hd.congr_of_eventuallyEq
    ((eventually_lt_nhds hs.2).mono fun r hr => (a.symmetric p (sub_pos.mpr hr) _ _).symm))

end CNSAV.Spatial
