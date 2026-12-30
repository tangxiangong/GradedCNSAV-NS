import CNSAV.SupportingFace
import CNSAV.ReferenceGeometry

/-! Recognition of a proper triangle face by a supporting affine nodal function. -/

namespace CNSAV.FEM
open Set Metric MeasureTheory Filter Domain
open scoped Topology RealInnerProductSpace
namespace Fan

variable {Ω : Polygon} {S E F K : Set Plane} {u v w x y z c p q : Plane}
    {a b d s t : ℝ} {L H : Plane →L[ℝ] ℝ} {T U : Triangle} {i j : Fin 2}

/-- Every affine image of a reference vertex belongs to its cell. -/
theorem vertex_mem (hx : x ∈ T.map '' vertices) : x ∈ T.cell := by
  rw [T.cell_hull]
  exact subset_convexHull ℝ _ hx

/-- A generating subset of the three vertices whose hull meets the open
cell must contain all three. This uses the linear part of a nodal hat. -/
theorem full_face (hs : S ⊆ T.map '' vertices)
    (hx : x ∈ interior T.cell) (hh : x ∈ convexHull ℝ S) : T.map '' vertices ⊆ S := by
  classical
  intro p hp
  by_contra hn
  let f := fun z : Plane => if z=p then (1:ℝ) else 0
  let H := T.vertexSlope f
  let d := f T.origin-H T.origin
  have he (z : Plane) (hz : z ∈ T.map '' vertices) : d-(-H) z=f z := by
    obtain ⟨y,hy,rfl⟩ := hz
    have h := T.interpolate_vertex f hy
    rw [Triangle.interpolate,map_sub] at h
    rw [ContinuousLinearMap.neg_apply]
    unfold d H
    linarith only [h]
  have heq (z : Plane) (hz : z ∈ S) : (-H) z=d := by
    have h := he z (hs hz)
    rw [show f z=0 from if_neg (by rintro rfl; exact hn hz)] at h
    exact (sub_eq_zero.mp h).symm
  have hw : Support T.cell (-H) d := by
    refine ⟨?_,p,vertex_mem hp,?_⟩
    · rw [T.cell_hull]
      intro z hz
      apply hull_le _ hz
      intro y hy
      apply sub_nonneg.mp
      rw [he _ hy]
      unfold f
      split <;> norm_num
    · apply sub_pos.mp
      rw [he _ hp]
      simp [f]
  have hv := hull_le (L := H) (d := -d)
    (fun y hy => by have := heq y hy; rw [ContinuousLinearMap.neg_apply] at this; linarith only [this]) hh
  have hl := hw.strict hx
  rw [ContinuousLinearMap.neg_apply] at hl
  linarith only [hv,hl]

/-- Face-to-face intersection and distinct vertex sets imply disjoint interiors. -/
theorem disjoint_of_face (h : T.cell ∩ U.cell=convexHull ℝ (T.map '' vertices ∩ U.map '' vertices))
    (hne : T.map '' vertices ≠ U.map '' vertices) : Disjoint (interior T.cell) (interior U.cell) := by
  rw [Set.disjoint_left]
  intro x hx hy
  have hm : x ∈ convexHull ℝ (T.map '' vertices ∩ U.map '' vertices) :=
    h ▸ (show x ∈ T.cell ∩ U.cell from ⟨interior_subset hx,interior_subset hy⟩)
  exact hne (Subset.antisymm ((full_face inter_subset_left hx hm).trans inter_subset_right)
    ((full_face inter_subset_right hy hm).trans inter_subset_left))

end Fan

end CNSAV.FEM
