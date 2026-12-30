import CNSAV.PolygonSides

/-! Two different maximal polygon sides meet only at common endpoints. -/

namespace CNSAV.FEM
open Set Metric MeasureTheory Filter Domain
open scoped Topology RealInnerProductSpace
namespace Fan

variable {Ω : Polygon} {S E F K : Set Plane} {u v w x y z c p q : Plane}
    {a b d s t : ℝ} {L H : Plane →L[ℝ] ℝ} {T U : Triangle} {i j : Fin 2}

/-- A maximal side is convex. -/
theorem Side.convex (h : Side Ω S E) : Convex ℝ E := by
  obtain ⟨x,_,y,_,_,rfl⟩ := h.endpoints
  exact convex_segment _ _

/-- If one endpoint is strictly below the other side's supporting level,
the intersection can only be the opposite endpoint. -/
theorem Side.only (h : Side Ω S E) (hu : u ∈ closure Ω.region)
    (hv : v ∈ closure Ω.region) (hn : v ∉ E)
    (hx : x ∈ segment ℝ u v) (he : x ∈ E) : x=u := by
  obtain ⟨L,d,hs,rfl⟩ := h.support
  have hl := (hs.bound _ hv).lt_of_ne (fun e => hn ⟨hv,e⟩)
  rw [segment_symm] at hx
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := hx
  rcases ha.eq_or_lt with eq|ha
  · subst a
    rw [zero_add] at hab
    simp [hab]
  exact False.elim ((strict_left ha hb hab hl (hs.bound _ hu)).ne he.2)

/-- A side which contains two distinct points of a second side
contains that whole side. -/
theorem Side.contains (h : Side Ω S F) (g : Side Ω S E)
    (hx : x ∈ E ∩ F) (hy : y ∈ E ∩ F) (hne : x ≠ y) : E ⊆ F := by
  obtain ⟨u,_,v,_,_,rfl⟩ := g.endpoints
  have hu := g.closed (left_mem_segment ℝ u v)
  have hv := g.closed (right_mem_segment ℝ u v)
  have hv' : v ∈ F := by
    by_contra hn
    exact hne ((h.only hu hv hn hx.1 hx.2).trans (h.only hu hv hn hy.1 hy.2).symm)
  have hu' : u ∈ F := by
    by_contra hn
    rw [segment_symm] at hx hy
    exact hne ((h.only hv hu hn hx.1 hx.2).trans (h.only hv hu hn hy.1 hy.2).symm)
  exact h.convex.segment_subset hu' hv'

/-- Distinct maximal sides can share only a vertex, for either orientation. -/
theorem Side.corner (h : Side Ω S F) (g : Side Ω S (segment ℝ u v))
    (hne : segment ℝ u v ≠ F) (hx : x ∈ segment ℝ u v) (hy : x ∈ F) : x=u ∨ x=v := by
  have hu := g.closed (left_mem_segment ℝ u v)
  have hv := g.closed (right_mem_segment ℝ u v)
  by_cases hv' : v ∈ F
  · by_cases hu' : u ∈ F
    · have hs := h.convex.segment_subset hu' hv'
      obtain ⟨a,_,b,_,hab,he⟩ := g.endpoints
      have ha : a ∈ segment ℝ u v := he.symm ▸ left_mem_segment _ _ _
      have hb : b ∈ segment ℝ u v := he.symm ▸ right_mem_segment _ _ _
      exact False.elim (hne (Subset.antisymm hs (g.contains h ⟨hs ha,ha⟩ ⟨hs hb,hb⟩ hab)))
    · exact Or.inr (h.only hv hu hu' ((segment_symm ℝ u v) ▸ hx) hy)
  · exact Or.inl (h.only hu hv hv' hx hy)

end Fan

end CNSAV.FEM
