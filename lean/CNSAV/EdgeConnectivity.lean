import CNSAV.FullEdges
import CNSAV.AvoidVertices

/-! Connectivity across complete edges, including boundary triangles and meshes without an interior vertex. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {x y z c : Plane} {φ : Plane → ℝ} {f : Plane → Plane}
    {s t a C : ℝ} {p q : Scalar Ω} {u v : Velocity Ω} {B : Radii Ω}
variable {n : ℕ} {h A κ : ℝ} {mesh : Triangulation Ω n h A}
    {T U : Triangle} {i j : Fin n} {ψ : Plane → ℝ} {r d M : ℝ}
    {b g w : Plane} {e : Element} {k : Plane → ℝ}
namespace Mixed
open Fan
variable {l m r₁ : Fin 3} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Plane → ℝ} {p₀ : Plane}
open scoped Classical
variable {D : Set Plane} {I : Set (Fin n)} {i₁ i₂ i₃ : Fin n} {k₁ k₂ k₃ : Fin 3}

private theorem nontrivial_hull {z : Plane} (hz : z ∈ convexHull ℝ D) (he : z ∉ D) :
    D.Nontrivial := by
  by_contra hn
  rcases (not_nontrivial_iff.mp hn).eq_empty_or_singleton with h|⟨x,h⟩
  · simp [h] at hz
  rw [h,convexHull_singleton] at hz
  exact he (h.symm ▸ hz)

/-- A nontrivial partition of the finite cells has a complete common
edge across the cut. The connecting segment avoids every mesh node. -/
theorem edge_cut (mesh : Triangulation Ω n h A) (hi : I.Nonempty)
    (hj : Iᶜ.Nonempty) : ∃ i ∈ I, ∃ j ∉ I, Joined mesh i j := by
  let Z := ⋃ i, range (node (mesh.elem i))
  have hf : Z.Finite := finite_iUnion (fun _ => finite_range _)
  let P := fun J : Set (Fin n) => ⋃ i ∈ J, (mesh.elem i).cell
  have hc (J) : IsClosed (P J) :=
    (Set.toFinite J).isClosed_biUnion (fun i _ => (mesh.elem i).compact.isClosed)
  obtain ⟨l,hl⟩ := hi
  obtain ⟨m,hm⟩ := hj
  obtain ⟨x,hx,y,hy,hs⟩ := avoid_finite (mesh.elem l) (mesh.elem m) hf
  have hsub : segment ℝ x y ⊆ P I ∪ P Iᶜ := by
    intro z hz
    have hz' := Ω.convex.closure.segment_subset (mesh.cell_subset l hx)
      (mesh.cell_subset m hy) hz
    rw [← mesh.cover] at hz'
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz'
    by_cases he : i ∈ I
    · exact Or.inl (mem_biUnion he hi)
    exact Or.inr (mem_biUnion (show i ∈ Iᶜ from he) hi)
  obtain ⟨z,hz,hz₁,hz₂⟩ := isPreconnected_closed_iff.mp
    (convex_segment x y).isPreconnected _ _ (hc I) (hc Iᶜ) hsub
      ⟨x,left_mem_segment _ _ _,mem_biUnion hl hx⟩
      ⟨y,right_mem_segment _ _ _,mem_biUnion hm hy⟩
  obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp hz₁
  obtain ⟨j,hj,hj'⟩ := mem_iUnion₂.mp hz₂
  have hne : i ≠ j := fun h => hj (h ▸ hi)
  have he := mesh.conforming i j hne
  rw [← node_range,← node_range] at he
  have ha := he.subset (show z ∈ (mesh.elem i).cell ∩ (mesh.elem j).cell from ⟨hi',hj'⟩)
  obtain ⟨u,hu,v,hv,huv⟩ := nontrivial_hull ha (fun h => hs z hz (mem_iUnion.mpr ⟨i,h.1⟩))
  exact ⟨i,hi,j,hj,hne,u,v,⟨huv,hu.1,hv.1⟩,huv,hu.2,hv.2⟩

end Mixed

end CNSAV.Domain
