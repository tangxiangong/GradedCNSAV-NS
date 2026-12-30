import CNSAV.PolygonFan
import CNSAV.FiniteShapes

/-! Initial conforming triangulation of every admissible polygon, with an interior vertex on each cell. -/

namespace CNSAV.FEM
open Set Metric MeasureTheory Filter Domain
open scoped Topology RealInnerProductSpace
namespace Fan

variable {Ω : Polygon} {S E F K : Set Plane} {u v w x y z c p q : Plane}
    {a b d s t : ℝ} {L H : Plane →L[ℝ] ℝ} {T U : Triangle} {i j : Fin 2}

/-- The interior vertex property on a specified physical triangle. -/
def InteriorVertex (Ω : Polygon) (T : Triangle) := ∃ x ∈ T.map '' vertices, x ∈ Ω.region

/-- Assemble all cones with one vertex in the open polygon. The generator
set can have any finite size and can contain redundant points. -/
theorem initial (Ω : Polygon) :
    ∃ (n : ℕ) (h A : ℝ) (mesh : Triangulation Ω n h A),
      1 ≤ A ∧ ∀ i, InteriorVertex Ω (mesh.elem i) := by
  classical
  obtain ⟨s,hs⟩ := Ω.polygonal
  obtain ⟨c,hc⟩ := Ω.nonempty
  let P := {E | Side Ω (s : Set Plane) E}
  letI : Fintype P := (sides_finite Ω s.finite_toSet).fintype
  have cover (x : Plane) (hx : x ∈ closure Ω.region) :
      ∃ (E : P) (z : Plane), z ∈ E.val ∧ x ∈ segment ℝ c z := by
    obtain ⟨z,hz,hn,he⟩ := radial hc hx
    obtain ⟨E,hE,h⟩ := sides_cover s.finite_toSet hs hz hn
    exact ⟨⟨E,hE⟩,z,h,he⟩
  obtain ⟨E,_⟩ := cover c (subset_closure hc)
  let n := Fintype.card P
  let f : Fin n ≃ P := (Fintype.equivFin P).symm
  letI : Nonempty (Fin n) := ⟨f.symm E⟩
  choose T hT using fun i => cone (show Side Ω (s : Set Plane) (f i).val from (f i).property) hc
  obtain ⟨h,A,ha,diameter,largest,shape⟩ := common_shape T
  have hd {i j} (hij : i ≠ j) : (f i).val ≠ (f j).val :=
    fun e => hij (f.injective (Subtype.ext e))
  have he : (⋃ i, (T i).cell)=closure Ω.region := by
    refine Subset.antisymm (iUnion_subset fun i => (hT i).subset hc) ?_
    intro x hx
    obtain ⟨F,z,hz,hx⟩ := cover x hx
    obtain ⟨i,rfl⟩ := f.surjective F
    exact mem_iUnion.mpr ⟨i,by rw [(hT i).cell]; exact mem_iUnion₂.mpr ⟨z,hz,hx⟩⟩
  let mesh : Triangulation Ω n h A :=
    ⟨T,he,fun i j h => (hT i).disjoint (hT j) hc (hd h),
      fun i j h => (hT i).inter (hT j) hc (hd h),diameter,largest,shape⟩
  refine ⟨n,h,A,mesh,ha,?_⟩
  intro i
  obtain ⟨x,y,_,_,hv⟩ := (hT i).corners
  exact ⟨c,show c ∈ (T i).map '' vertices by rw [hv]; simp,hc⟩

end Fan

end CNSAV.FEM
