import CNSAV.SideTriangles
import CNSAV.SideFrame
import CNSAV.RadialBoundary

/-! Affine triangles with a common center and one maximal external side each. -/

namespace CNSAV.FEM
open Set Metric MeasureTheory Filter Domain
open scoped Topology RealInnerProductSpace
namespace Fan

variable {Ω : Polygon} {S E F K : Set Plane} {u v w x y z c p q : Plane}
    {a b d s t : ℝ} {L H : Plane →L[ℝ] ℝ} {T U : Triangle} {i j : Fin 2}

/-- The physical vertices of one cell in the fan. -/
structure Cone (Ω : Polygon) (S : Set Plane) (c : Plane) (E : Set Plane)
    (T : Triangle) : Prop where
  /-- The base of the triangle is one whole boundary edge. -/
  side : Side Ω S E
  /-- The apex is the center and the other vertices are the endpoints of E. -/
  corners : ∃ x y, x ≠ y ∧ E=segment ℝ x y ∧ T.map '' FEM.vertices={c,x,y}

/-- Construct one triangle for each side. -/
theorem cone (h : Side Ω S E) (hc : c ∈ Ω.region) : ∃ T, Cone Ω S c E T := by
  obtain ⟨x,_,y,_,hne,rfl⟩ := h.endpoints
  obtain ⟨T,ht⟩ := side_frame h hc hne
  exact ⟨T,h,x,y,hne,rfl,ht⟩

/-- The closed cone equals the union of all radii to its base. -/
theorem Cone.cell (h : Cone Ω S c E T) : T.cell=⋃ z ∈ E, segment ℝ c z := by
  obtain ⟨x,y,_,rfl,he⟩ := h.corners
  rw [T.cell_hull,he,convexHull_insert (insert_nonempty _ _),convexHull_pair,
    convexJoin_singleton_left]

/-- The fan stays inside the prescribed domain closure. -/
theorem Cone.subset (h : Cone Ω S c E T) (hc : c ∈ Ω.region) :
    T.cell ⊆ closure Ω.region := by
  rw [h.cell]
  exact iUnion₂_subset fun _ hz =>
    Ω.convex.closure.segment_subset (subset_closure hc) (h.side.closed hz)

/-- Distinct cones meet in the convex hull of their common vertices. -/
theorem Cone.inter (h : Cone Ω S c E T) (g : Cone Ω S c F U) (hc : c ∈ Ω.region) (hne : E ≠ F) :
    T.cell ∩ U.cell=convexHull ℝ (T.map '' vertices ∩ U.map '' vertices) := by
  obtain ⟨u,v,_,rfl,he⟩ := h.corners
  obtain ⟨y,z,_,rfl,hf⟩ := g.corners
  rw [T.cell_hull,U.cell_hull,he,hf]
  exact common h.side g.side hc hne

/-- Exactly the two base vertices are exterior vertices. -/
theorem Cone.external (h : Cone Ω S c E T) (hc : c ∈ Ω.region) :
    convexHull ℝ ((T.map '' vertices) \ Ω.region)=E := by
  obtain ⟨u,v,_,rfl,he⟩ := h.corners
  have hu := h.side.outside (left_mem_segment ℝ u v)
  have hv := h.side.outside (right_mem_segment ℝ u v)
  have hf : ({c,u,v} : Set Plane) \ Ω.region={u,v} := by
    ext z
    simp only [mem_diff,mem_insert_iff,mem_singleton_iff]
    constructor
    · rintro ⟨rfl|a,hn⟩
      · exact False.elim (hn hc)
      exact a
    · rintro (rfl|rfl)
      · exact ⟨Or.inr (Or.inl rfl),hu⟩
      exact ⟨Or.inr (Or.inr rfl),hv⟩
  rw [he,hf,convexHull_pair]

/-- Distinct sides give disjoint open cells. -/
theorem Cone.disjoint (h : Cone Ω S c E T) (g : Cone Ω S c F U) (hc : c ∈ Ω.region)
    (hne : E ≠ F) : Disjoint (interior T.cell) (interior U.cell) := by
  apply disjoint_of_face (h.inter g hc hne)
  intro he
  exact hne (by rw [← h.external hc,← g.external hc,he])

end Fan

end CNSAV.FEM
