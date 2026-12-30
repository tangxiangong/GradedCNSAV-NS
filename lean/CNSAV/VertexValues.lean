import CNSAV.VertexFormula

/-! Closed-cell assembly and the physical zero trace of the global vertex interpolant. -/

namespace CNSAV.FEM
open Set MeasureTheory Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
variable {Ω : Polygon} {n : ℕ} {h A : ℝ} {mesh : Triangulation Ω n h A}
    {T : Triangle} {x y : Plane} {a b : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {data : Plane → E}

namespace Triangulation

/-- Membership of a physical triangle implies membership of the closed polygon. -/
theorem cell_subset (mesh : Triangulation Ω n h A) (i : Fin n) :
    (mesh.elem i).cell ⊆ closure Ω.region := by
  rw [← mesh.cover]
  exact subset_iUnion (fun j => (mesh.elem j).cell) i

/-- Select one incident element, evaluating outside the closed polygon as zero. -/
noncomputable def vertexField (mesh : Triangulation Ω n h A) (data : Plane → E) (x : Plane) : E := by
  classical
  exact if h : ∃ i, x ∈ (mesh.elem i).cell then (mesh.elem h.choose).interpolate data x else 0

/-- Face conformity makes the choice of element immaterial, even at vertices. -/
theorem vertexField_eq (mesh : Triangulation Ω n h A) (data : Plane → E) (i : Fin n) :
    EqOn (mesh.vertexField data) ((mesh.elem i).interpolate data) (mesh.elem i).cell := by
  intro z hz
  have he : ∃ i, z ∈ (mesh.elem i).cell := ⟨i,hz⟩
  rw [vertexField,dif_pos he]
  exact Triangle.interpolate_match mesh data _ i he.choose_spec hz

/-- Values vanishing off the open polygon give a piecewise affine interpolant
vanishing on its entire boundary. A positive weight on an interior vertex
would force the combination into the open polygon by convexity. -/
theorem vertexField_zero (mesh : Triangulation Ω n h A) (hd : ∀ z ∉ Ω.region, data z=0)
    (hx : x ∉ Ω.region) : mesh.vertexField data x=0 := by
  by_cases hi : ∃ i, x ∈ (mesh.elem i).cell
  · obtain ⟨i,hi⟩ := hi
    rw [mesh.vertexField_eq data i hi]
    let p := (mesh.elem i).interpolate data
    let K := {z | z ∈ closure Ω.region ∧ (z ∉ Ω.region → p z=0)}
    have hv : (mesh.elem i).map '' vertices ⊆ K := by
      rintro _ ⟨v,hv,rfl⟩
      exact ⟨mesh.cell_subset i ⟨_,subset_convexHull ℝ vertices hv,rfl⟩,
        fun h => ((mesh.elem i).interpolate_vertex data hv).trans (hd _ h)⟩
    have hc : Convex ℝ K := by
      rintro u ⟨hu,hu'⟩ v ⟨hv,hv'⟩ a b ha hb hab
      refine ⟨Ω.convex.closure hu hv ha hb hab,fun hz => ?_⟩
      have h₁ : a • p u=0 := by
        rcases ha.eq_or_lt with h|h
        · rw [← h,zero_smul]
        · rw [hu' (fun h' => hz (interior_subset
            (Ω.convex.combo_interior_closure_mem_interior
              (by rwa [Ω.isOpen.interior_eq]) hv h hb hab))),smul_zero]
      have h₂ : b • p v=0 := by
        rcases hb.eq_or_lt with h|h
        · rw [← h,zero_smul]
        · rw [hv' (fun h' => hz (interior_subset
            (Ω.convex.combo_closure_interior_mem_interior hu
              (by rwa [Ω.isOpen.interior_eq]) ha h hab))),smul_zero]
      exact ((mesh.elem i).interpolate_combo data u v hab).trans
        (by change a • p u+b • p v=0; rw [h₁,h₂,add_zero])
    rw [Triangle.cell_hull] at hi
    exact (convexHull_min hv hc hi).2 hx
  · rw [vertexField,dif_neg hi]

/-- At each interior point the global field agrees locally with the same affine function. -/
theorem vertexField_interior (mesh : Triangulation Ω n h A) (data : Plane → E)
    {i : Fin n} (hx : x ∈ interior (mesh.elem i).cell) :
    mesh.vertexField data =ᶠ[𝓝 x] (mesh.elem i).interpolate data :=
  Eventually.mono (mem_interior_iff_mem_nhds.mp hx : ∀ᶠ y in 𝓝 x, y ∈ (mesh.elem i).cell)
    fun _ hy => mesh.vertexField_eq data i hy

end Triangulation

end CNSAV.FEM
