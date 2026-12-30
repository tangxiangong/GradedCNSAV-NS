import CNSAV.SupportCoordinates

/-! Moving a polygon support through an isolated maximizing vertex until a second generator is reached. -/

namespace CNSAV.FEM
open Set Metric MeasureTheory Filter Domain
open scoped Topology RealInnerProductSpace
namespace Fan

variable {Ω : Polygon} {S E F K : Set Plane} {u v w x y z c p q : Plane}
    {a b d s t : ℝ} {L H : Plane →L[ℝ] ℝ} {T U : Triangle} {i j : Fin 2}

/-- Minimize a real-valued ratio on a nonempty finite set. -/
theorem finite_min (hf : S.Finite) (hn : S.Nonempty) (f : Plane → ℝ) :
    ∃ x ∈ S, ∀ y ∈ S, f x ≤ f y := by
  obtain ⟨z,hz⟩ := hn
  obtain ⟨x,hx,hm⟩ := hf.toFinset.exists_min_image f ⟨z,hf.mem_toFinset.mpr hz⟩
  exact ⟨x,hf.mem_toFinset.mp hx,fun y hy => hm y (hf.mem_toFinset.mpr hy)⟩

/-- A ratio of gaps provides the first positive step to a second maximizer. -/
theorem tie (hf : S.Finite) (h : ∀ x ∈ S, L x ≤ L p)
    (he : ∀ x ∈ S, L x=L p → x=p) (ha : ∃ x ∈ convexHull ℝ S, H p < H x) :
    ∃ (t : ℝ) (v : Plane), 0 < t ∧ v ∈ S ∧ p ≠ v ∧
      (L+t • H) v=(L+t • H) p ∧ ∀ y ∈ S, (L+t • H) y ≤ (L+t • H) p := by
  have hn : {x ∈ S | H p < H x}.Nonempty := by
    obtain ⟨z,hz,ht⟩ := ha
    by_contra hz'
    exact ht.not_ge (hull_le (L := H) (d := H p)
      (fun x hx => le_of_not_gt fun hu => hz' ⟨x,hx,hu⟩) hz)
  let f := fun x => (L p-L x)/(H x-H p)
  obtain ⟨v,⟨hv,hv'⟩,hm⟩ := finite_min (hf.sep _) hn f
  have hne : p ≠ v := fun e => hv'.ne (congrArg H e)
  have ht : 0 < f v := div_pos
    (sub_pos.mpr ((h v hv).lt_of_ne (fun eq => hne (he v hv eq).symm))) (sub_pos.mpr hv')
  refine ⟨f v,v,ht,hv,hne,?_,?_⟩
  · have hu : f v*(H v-H p)=L p-L v := div_mul_cancel₀ _ (sub_pos.mpr hv').ne'
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    linarith only [hu]
  · intro y hy
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    rcases le_or_gt (H y) (H p) with h₀|h₀
    · exact add_le_add (h y hy) (mul_le_mul_of_nonneg_left h₀ ht.le)
    · have hu := (le_div_iff₀ (sub_pos.mpr h₀)).mp (hm y ⟨hy,h₀⟩)
      linarith only [hu]

/-- At every boundary point of a finite polygon one can choose a proper
support with at least two distinct generators, including at a vertex. -/
theorem paired (hf : S.Finite) (hs : closure Ω.region=convexHull ℝ S)
    (hp : p ∈ closure Ω.region) (hn : p ∉ Ω.region) :
    ∃ (L : Plane →L[ℝ] ℝ) (x y : Plane), Support (closure Ω.region) L (L p) ∧
      x ∈ S ∧ y ∈ S ∧ x ≠ y ∧ L x=L p ∧ L y=L p := by
  obtain ⟨c,hc⟩ := Ω.nonempty
  obtain ⟨L,hL⟩ := geometric_hahn_banach_open_point Ω.convex Ω.isOpen hn
  have h₀ : Support (closure Ω.region) L (L p) := by
    refine ⟨?_,c,subset_closure hc,hL c hc⟩
    exact fun _ hx => closure_minimal (fun y hy => (hL y hy).le)
      (isClosed_le L.continuous continuous_const) hx
  have h : ∀ x ∈ S, L x ≤ L p := fun x hx =>
    h₀.bound _ (hs.symm ▸ subset_convexHull ℝ S hx)
  have hg := on_level h (hs ▸ hp : p ∈ convexHull ℝ S) rfl
  obtain ⟨x,hx,he⟩ := (convexHull_nonempty_iff.mp ⟨_,hg⟩)
  by_cases a : ∃ y ∈ S, x ≠ y ∧ L y=L p
  · obtain ⟨y,hy,he',h₁⟩ := a
    exact ⟨L,x,y,h₀,hx,hy,he',he,h₁⟩
  have hu : ∀ y ∈ S, L y=L p → y=x :=
    fun y hy eq => Classical.byContradiction fun ne => a ⟨y,hy,Ne.symm ne,eq⟩
  have eq : p=x := convexHull_min (t := {x})
    (fun z hz => show z=x from hu z hz.1 hz.2) (convex_singleton _) hg
  subst x
  obtain ⟨H,hh,ha⟩ := pivot (hL c hc)
    (interior_maximal subset_closure Ω.isOpen hc)
  obtain ⟨t,y,_,hy,hn',ht,hb⟩ := tie hf h hu (H := H) (hs ▸ ha)
  refine ⟨L+t • H,p,y,⟨?_,c,subset_closure hc,?_⟩,hx,hy,hn',rfl,ht⟩
  · rw [hs]
    exact fun _ hq => hull_le hb hq
  · simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,hh]
    exact add_lt_add_right (hL c hc) _

end Fan

end CNSAV.FEM
