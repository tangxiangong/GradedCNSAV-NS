import CNSAV.Parallelogram
import Mathlib.Tactic.DeriveFintype

/-! Uniform parallelogram subdivisions and their two triangular halves. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
variable {i j k m n : ℕ} {x y z : Plane} {r s t a b c : ℝ} {φ ψ : Plane → ℝ}
    {T : Triangle} {Ω : Polygon}

/-- One oriented cell, with the upper half selected by `true`. -/
structure Tile (m : ℕ) where
  /-- Horizontal box number, starting at zero. -/
  i : Fin m
  /-- Vertical box number. -/
  j : Fin m
  /-- Above or below the diagonal of slope minus one. -/
  upper : Bool
  deriving Fintype, DecidableEq

/-- Parameter coordinates in units of one subdivision. -/
noncomputable def gridCoord (m : ℕ) (k : Fin 2) : Plane →ₗ[ℝ] ℝ :=
  (m:ℝ) • ((EuclideanSpace.proj k).toLinearMap.comp F.symm.toLinearEquiv.toLinearMap)

/-- Evaluate either scaled coordinate. -/
theorem gridCoord_apply (m : ℕ) (k : Fin 2) (x : Plane) :
    gridCoord m k x=m*(F.symm x k) := rfl

/-- Linear functionals cutting out vertical, horizontal and diagonal strips. -/
noncomputable def line (m : ℕ) : Fin 3 → Plane →ₗ[ℝ] ℝ :=
  ![gridCoord m 0,gridCoord m 1,gridCoord m 0+gridCoord m 1]

namespace Tile
variable (u : Tile m)

include u in
/-- A nonempty index certifies a positive subdivision count. -/
theorem positive : 0 < m := u.i.pos

include u in
/-- Positive scaling as a real number. -/
theorem scale_pos : 0 < (m:ℝ) := by exact_mod_cast u.positive

/-- Index of the lower support line in each of the three directions. -/
def floor (u : Tile m) : Fin 3 → ℕ :=
  ![u.i.val,u.j.val,u.i.val+u.j.val+u.upper.toNat]

/-- Parameter origin for the reference triangle. -/
noncomputable def origin (u : Tile m) : Plane :=
  (m:ℝ)⁻¹ • !₂[(u.i.val:ℝ)+u.upper.toNat,(u.j.val:ℝ)+u.upper.toNat]

/-- Signed parameter step for this half of the parallelogram. -/
noncomputable def step (u : Tile m) :=
  if u.upper then -((m:ℝ)⁻¹) else (m:ℝ)⁻¹

/-- Absolute value of either signed step. -/
theorem abs_step : |u.step|=(m:ℝ)⁻¹ := by
  unfold step
  split <;> simp [abs_of_pos (inv_pos.mpr u.scale_pos)]

/-- Nondegeneracy in either orientation. -/
theorem step_ne : u.step ≠ 0 := abs_pos.mp (u.abs_step.symm ▸ inv_pos.mpr u.scale_pos)

/-- Physical triangle with the specified diagonal. -/
noncomputable def triangle := slant u.origin u.step_ne

/-- Dimensionless Cartesian offsets from the lower left corner of the box. -/
noncomputable def offset (u : Tile m) (x : Plane) : Plane :=
  !₂[gridCoord m 0 x-u.i.val,gridCoord m 1 x-u.j.val]

/-- On the upper half both offsets run backwards. -/
theorem map_offset (y : Plane) :
    u.offset (u.triangle.map y)=if u.upper then !₂[1-y 0,1-y 1] else y := by
  have hm := u.scale_pos.ne'
  ext i
  fin_cases i <;> cases hu : u.upper <;>
    simp [offset,triangle,slant_map,origin,step,hu,gridCoord_apply] <;>
    field_simp <;> ring

end Tile

end CNSAV.Experiment
