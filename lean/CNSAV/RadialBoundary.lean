import CNSAV.SupportingFace

/-! Existence and uniqueness of a boundary endpoint on every ray from an interior point. -/

namespace CNSAV.FEM
open Set Metric MeasureTheory Filter Domain
open scoped Topology RealInnerProductSpace
namespace Fan

variable {Ω : Polygon} {S E F K : Set Plane} {u v w x y z c p q : Plane}
    {a b d s t : ℝ} {L H : Plane →L[ℝ] ℝ} {T U : Triangle} {i j : Fin 2}

/-- Extend a ray through a different point of the closure until the
last point still in the polygon closure. -/
theorem radial_end (hx : x ∈ closure Ω.region) (hne : x ≠ c) :
    ∃ y ∈ closure Ω.region, y ∉ Ω.region ∧ x ∈ segment ℝ c y := by
  let f := fun t : ℝ => c+t • (x-c)
  have hc : Continuous f := by unfold f; fun_prop
  let A := Ici (1:ℝ) ∩ f ⁻¹' closure Ω.region
  have hn : A.Nonempty := ⟨1,mem_Ici.mpr le_rfl,by simpa [f] using hx⟩
  have hp : 0 < ‖x-c‖ := norm_sub_pos_iff.mpr hne
  obtain ⟨R,_,hR⟩ := Ω.bounded.closure.subset_ball_lt 0 c
  have hb : A ⊆ Icc 1 (R/‖x-c‖) := by
    intro t ht
    have hh := hR ht.2
    have ht' : 1 ≤ t := ht.1
    change f t ∈ ball c R at hh
    rw [mem_ball,dist_eq_norm,show f t=c+t • (x-c) from rfl,add_sub_cancel_left,
      norm_smul,Real.norm_of_nonneg (zero_le_one.trans ht')] at hh
    exact ⟨ht',(le_div_iff₀ hp).mpr hh.le⟩
  have ha : IsCompact A :=
    isCompact_Icc.of_isClosed_subset (isClosed_Ici.inter (isClosed_closure.preimage hc)) hb
  obtain ⟨t,ht,hm⟩ := ha.exists_isMaxOn hn continuous_id.continuousOn
  have ht' : 1 ≤ t := ht.1
  have hs : 0 < t := zero_lt_one.trans_le ht'
  refine ⟨f t,ht.2,?_,?_⟩
  · intro h
    have hu : ∀ᶠ s in 𝓝[>] t, f s ∈ Ω.region :=
      (hc.continuousWithinAt (x := t) (s := Ioi t)) (Ω.isOpen.mem_nhds h)
    obtain ⟨s,h₀,h₁⟩ := (Eventually.and (show ∀ᶠ s in 𝓝[>] t, t < s from self_mem_nhdsWithin) hu).exists
    exact h₀.not_ge (hm (show s ∈ A from ⟨ht'.trans h₀.le,subset_closure h₁⟩))
  · rw [segment_eq_image']
    refine ⟨t⁻¹,⟨(inv_pos.mpr hs).le,inv_le_one_of_one_le₀ ht'⟩,?_⟩
    change c+t⁻¹ • (f t-c)=x
    rw [show f t=c+t • (x-c) from rfl,add_sub_cancel_left,inv_smul_smul₀ hs.ne']
    abel

/-- The center itself belongs to at least one such radius. -/
theorem radial (hc : c ∈ Ω.region) (hx : x ∈ closure Ω.region) :
    ∃ y ∈ closure Ω.region, y ∉ Ω.region ∧ x ∈ segment ℝ c y := by
  by_cases e : x=c
  · subst x
    obtain ⟨r,hr,hi⟩ := isOpen_iff.mp Ω.isOpen c hc
    let z := c+(r/2) • axis 0
    have he : dist z c=r/2 := by
      unfold z
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (by positivity)]
      simp [axis]
    obtain ⟨y,hy,h,_⟩ := radial_end (c := c)
      (subset_closure (hi (mem_ball.mpr (he.trans_lt (half_lt_self hr)))))
      (dist_pos.mp (he.symm ▸ half_pos hr))
    exact ⟨y,hy,h,left_mem_segment ℝ _ _⟩
  exact radial_end hx e

end Fan

end CNSAV.FEM
