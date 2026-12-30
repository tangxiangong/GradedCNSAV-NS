import CNSAV.Lattice

/-! Open and closed cells as intersections of three unit-width lattice strips. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
variable {i j k m n : ℕ} {x y z : Plane} {r s t a b c : ℝ} {φ ψ : Plane → ℝ}
    {T : Triangle} {Ω : Polygon}
namespace Tile
variable {u v : Tile m} {l : Fin 3}

/-- First grid coordinate on the element map. -/
theorem horizontal_map (u : Tile m) (y : Plane) :
    gridCoord m 0 (u.triangle.map y)=(if u.upper then 1-y 0 else y 0)+u.i.val := by
  apply sub_eq_iff_eq_add.mp
  have h := congrArg (fun z : Plane => z 0) (u.map_offset y)
  cases hu : u.upper <;> simpa [offset,hu] using h

/-- Second grid coordinate on the element map. -/
theorem vertical_map (u : Tile m) (y : Plane) :
    gridCoord m 1 (u.triangle.map y)=(if u.upper then 1-y 1 else y 1)+u.j.val := by
  apply sub_eq_iff_eq_add.mp
  have h := congrArg (fun z : Plane => z 1) (u.map_offset y)
  cases hu : u.upper <;> simpa [offset,hu] using h

/-- A point belongs to the closed physical cell precisely when
both coordinates and their sum lie in the three indicated intervals. -/
theorem closed (u : Tile m) (x : Plane) :
    x ∈ u.triangle.cell ↔
      ∀ l, line m l x ∈ Icc (u.floor l:ℝ) (u.floor l+1) := by
  obtain ⟨y,rfl⟩ := u.triangle.bijective.2 x
  rw [Triangle.cell,u.triangle.bijective.1.mem_set_image,reference_iff]
  cases hu : u.upper <;>
    simp [Fin.forall_fin_succ,line,floor,horizontal_map,vertical_map,hu] <;>
    constructor <;> intro h <;> repeat' first | constructor | linarith

/-- With all endpoints removed these strips describe exactly the
interior, so no grid line crosses an open triangle. -/
theorem inside (u : Tile m) (x : Plane) :
    x ∈ interior u.triangle.cell ↔
      ∀ l, line m l x ∈ Ioo (u.floor l:ℝ) (u.floor l+1) := by
  obtain ⟨y,rfl⟩ := u.triangle.bijective.2 x
  rw [Triangle.map_inside,reference_open]
  cases hu : u.upper <;>
    simp [Fin.forall_fin_succ,line,floor,horizontal_map,vertical_map,hu] <;>
    constructor <;> intro h <;> repeat' first | constructor | linarith

/-- Each of the coordinate functionals is a lattice direction. -/
theorem grid_direction (m : ℕ) (k : Fin 2) :
    ∃ l : Fin 3, line m l=gridCoord m k := by
  fin_cases k
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩

/-- In an open triangle the side of any lattice line is fixed. -/
theorem separates (u : Tile m) (l : Fin 3) (n : ℕ) :
    (∀ x ∈ interior u.triangle.cell, line m l x < n) ∨
      (∀ x ∈ interior u.triangle.cell, (n:ℝ) < line m l x) := by
  rcases le_or_gt n (u.floor l) with h|h
  · right
    exact fun x hx => lt_of_le_of_lt (by exact_mod_cast h) (((u.inside x).mp hx) l).1
  · left
    exact fun x hx => lt_of_lt_of_le (((u.inside x).mp hx) l).2
      (by exact_mod_cast (show u.floor l+1 ≤ n from h))

end Tile

end CNSAV.Experiment
