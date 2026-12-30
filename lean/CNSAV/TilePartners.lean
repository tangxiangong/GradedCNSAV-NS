import CNSAV.BoxMesh
import CNSAV.MixedStability

/-! Pairing the two affine triangles in each experimental parallelogram and locating an interior vertex of the pair. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
variable {i j k m n : ℕ} {x y z : Plane} {r s t a b c : ℝ} {φ ψ : Plane → ℝ}
    {T : Triangle} {Ω : Polygon}
namespace Tile
variable {u v : Tile m} {l : Fin 3}
open Domain.Mixed FEM.Fan
variable {g : Tile m → Plane} {Y : Plane → ℝ} {q : Scalar box} {w : Velocity box}

/-- The other triangle on the same diagonal. -/
def partner (u : Tile m) : Tile m := ⟨u.i,u.j,!u.upper⟩

/-- Interchange of the two triangles preserves the finite enumeration. -/
theorem involution : Function.Involutive (partner (m := m)) :=
  fun u => by simp [partner]

/-- A strict grid test for points of the physical domain. -/
theorem strict_grid (hm : 0 < m) (x : Plane) :
    x ∈ box.region ↔ gridCoord m 0 x ∈ Ioo (0:ℝ) m ∧ gridCoord m 1 x ∈ Ioo (0:ℝ) m := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have h (t : ℝ) : (m:ℝ)*t ∈ Ioo (0:ℝ) m ↔ t ∈ Ioo 0 1 := by
    rw [mem_Ioo,mem_Ioo,mul_pos_iff_of_pos_left hp,mul_lt_iff_lt_one_right hp]
  rw [parameter_mem,square_open,gridCoord_apply,gridCoord_apply,h,h]

/-- Strictly intermediate indices represent interior vertices even on
the first and last strips. -/
theorem intermediate (hm : 2 ≤ m) (i : Fin m) :
    (i.val:ℝ) ∈ Ioo (0:ℝ) m ∨ (i.val:ℝ)+1 ∈ Ioo (0:ℝ) m := by
  by_cases hi : 0 < i.val
  · left
    rw [mem_Ioo]
    exact_mod_cast And.intro hi i.isLt
  right
  rw [mem_Ioo]
  exact ⟨by positivity,by exact_mod_cast (show i.val+1 < m by omega)⟩

/-- A vertex from one of the two triangles always lies strictly inside
the domain. This includes the two corner triangles with no such vertex. -/
theorem pair_vertex (hm : 2 ≤ m) (u : Tile m) :
    InteriorVertex box u.triangle ∨ InteriorVertex box u.partner.triangle := by
  have h (i j : Fin m) :
      InteriorVertex box (Tile.mk i j false).triangle ∨
      InteriorVertex box (Tile.mk i j true).triangle := by
    rcases intermediate hm i with hi|hi <;> rcases intermediate hm j with hj|hj
    · left
      refine ⟨_,⟨0,Red.vertex_valid 0,rfl⟩,?_⟩
      rw [strict_grid (by omega : 0 < m),horizontal_map,vertical_map]
      simpa using And.intro hi hj
    · left
      refine ⟨_,⟨axis 1,Red.vertex_valid 2,rfl⟩,?_⟩
      rw [strict_grid (by omega : 0 < m),horizontal_map,vertical_map]
      simpa [axis,add_comm] using And.intro hi hj
    · left
      refine ⟨_,⟨axis 0,Red.vertex_valid 1,rfl⟩,?_⟩
      rw [strict_grid (by omega : 0 < m),horizontal_map,vertical_map]
      simpa [axis,add_comm] using And.intro hi hj
    · right
      refine ⟨_,⟨0,Red.vertex_valid 0,rfl⟩,?_⟩
      rw [strict_grid (by omega : 0 < m),horizontal_map,vertical_map]
      simpa [add_comm] using And.intro hi hj
  rcases u with ⟨i,j,_|_⟩
  · exact h i j
  · exact (h i j).symm

end Tile

end CNSAV.Experiment
