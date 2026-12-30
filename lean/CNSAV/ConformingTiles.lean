import CNSAV.StripFaces
import CNSAV.VertexFormula
import CNSAV.LatticeVertices

/-! Face matching and disjoint triangle interiors at every positive subdivision count. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
variable {i j k m n : ℕ} {x y z : Plane} {r s t a b c : ℝ} {φ ψ : Plane → ℝ}
    {T : Triangle} {Ω : Polygon}
namespace Tile
variable {u v : Tile m} {l : Fin 3}

/-- The two closed triangles meet exactly in the convex hull of
their common vertices. This also covers the empty intersection. -/
theorem conforming (u v : Tile m) :
    u.triangle.cell ∩ v.triangle.cell=
      convexHull ℝ (u.triangle.map '' vertices ∩ v.triangle.map '' vertices) := by
  apply Subset.antisymm
  · rintro x ⟨hu,hv⟩
    rw [Triangle.cell_hull,convexHull_eq] at hu
    obtain ⟨ι,S,w,y,hw,he,hy,rfl⟩ := hu
    rw [Finset.centerMass_eq_of_sum_1 _ _ he] at hv ⊢
    apply positive_hull hw he
    intro j hj hp
    have h (i) (hi : i ∈ S) := (u.vertex_iff _).mp (hy i hi)
    refine ⟨hy j hj,(v.vertex_iff _).mpr ⟨(v.closed _).mpr ?_,(h j hj).2⟩⟩
    intro l
    have ht := (v.closed _).mp hv l
    rw [map_sum] at ht
    simp only [map_smul,smul_eq_mul] at ht
    exact strip_transfer (f := fun i => line m l (y i)) hw he
      (fun i hi => (u.closed _).mp (h i hi).1 l) ht hj hp
  · apply convexHull_min _ (u.triangle.convex.inter v.triangle.convex)
    exact fun x hx => ⟨((u.vertex_iff x).mp hx.1).1,((v.vertex_iff x).mp hx.2).1⟩

private theorem same_strip {a b : ℕ} (h : t ∈ Ioo (a:ℝ) (a+1))
    (g : t ∈ Ioo (b:ℝ) (b+1)) : a=b := by
  have h₁ : a < b+1 := by exact_mod_cast h.1.trans g.2
  have h₂ : b < a+1 := by exact_mod_cast g.1.trans h.2
  omega

/-- A point strictly inside two elements forces the horizontal
and vertical indices and then the half-box choice to agree. -/
theorem disjoint (hne : u ≠ v) : Disjoint (interior u.triangle.cell) (interior v.triangle.cell) := by
  apply disjoint_left.mpr
  intro x hx hy
  have h (l) := same_strip ((u.inside _).mp hx l) ((v.inside _).mp hy l)
  have hi : u.i=v.i := Fin.ext (h 0)
  have hj : u.j=v.j := Fin.ext (h 1)
  have ht : u.i.val+u.j.val+u.upper.toNat=v.i.val+v.j.val+v.upper.toNat := h 2
  rw [hi,hj] at ht
  have he : u.upper=v.upper := by
    cases hu : u.upper <;> cases hv : v.upper <;> simp [hu,hv] at ht ⊢
  exact hne (by cases u; cases v; simp_all)

end Tile

end CNSAV.Experiment
