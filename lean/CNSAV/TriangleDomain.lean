import CNSAV.VertexFormula
import CNSAV.ReferenceGeometry

/-! Use each nondegenerate physical triangle itself as an auxiliary polygon. -/

namespace CNSAV.FEM
open Set MeasureTheory Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
variable {Ω : Polygon} {n : ℕ} {h A : ℝ} {mesh : Triangulation Ω n h A}
    {T : Triangle} {x y : Plane} {a b : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {data : Plane → E}
namespace Triangle

/-- The interior of a triangle is dense in the entire closed element. -/
theorem closure_inside (T : Triangle) : closure (interior T.cell)=T.cell := by
  rw [T.convex.closure_interior_eq_closure_of_nonempty_interior T.open_nonempty,
    T.compact.isClosed.closure_eq]

/-- Polygon for local estimates on one open cell, with its actual
diameter and vertices, without any normalization of the domain. -/
noncomputable def domain (T : Triangle) : Polygon := by
  classical
  have h : (T.map '' vertices).Finite := (show vertices.Finite by simp [vertices]).image _
  refine ⟨interior T.cell,isOpen_interior,T.open_nonempty,
    T.compact.isBounded.subset interior_subset,T.convex.interior,h.toFinset,?_⟩
  rw [h.coe_toFinset,T.closure_inside,T.cell_hull]

/-- The local closure is exactly the closed triangle. -/
theorem closure_domain (T : Triangle) : closure T.domain.region=T.cell := T.closure_inside

/-- Opening a physical cell preserves its diameter. -/
theorem diam_domain (T : Triangle) : diam T.domain.region=diam T.cell := by
  rw [← diam_closure,T.closure_domain]

/-- All physical vertices belong to the local closed polygon. -/
theorem vertex_closed (T : Triangle) (hx : x ∈ vertices) : T.map x ∈ closure T.domain.region := by
  rw [T.closure_domain]
  exact ⟨_,subset_convexHull ℝ _ hx,rfl⟩

end Triangle

end CNSAV.FEM
