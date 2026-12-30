import CNSAV.TilePartners

/-! The quadratic diagonal trace is common to both halves and zero on exterior grid lines. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
variable {i j k m n : ℕ} {x y z : Plane} {r s t a b c : ℝ} {φ ψ : Plane → ℝ}
    {T : Triangle} {Ω : Polygon}
namespace Tile
variable {u v : Tile m} {l : Fin 3}
open Domain.Mixed FEM.Fan
variable {g : Tile m → Plane} {Y : Plane → ℝ} {q : Scalar box} {w : Velocity box}

/-- Product of the two affine factors incident to the diagonal. -/
noncomputable def weight (u : Tile m) (x : Plane) :=
  u.triangle.coordinate 0 x*u.triangle.coordinate 1 x

/-- The same expression in reference coordinates on either half. -/
theorem weight_map (u : Tile m) (y : Plane) : u.weight (u.triangle.map y)=y 0*y 1 := by
  simp [weight,Triangle.coordinate,Triangle.map]

/-- On the closed parallelogram the local formula is the smaller of
the two quadratic products. This makes the trace on the diagonal unique. -/
theorem weight_min (hx : x ∈ u.triangle.cell) :
    u.weight x=min (u.offset x 0*u.offset x 1) ((1-u.offset x 0)*(1-u.offset x 1)) := by
  obtain ⟨z,hz,rfl⟩ := hx
  obtain ⟨_,_,hz⟩ := (reference_iff _).mp hz
  rw [weight_map,map_offset]
  have h : z 0*z 1 ≤ (1-z 0)*(1-z 1) := by linarith
  cases hu : u.upper <;> simp [h]

/-- Nonzero diagonal values are strictly inside both coordinate strips. -/
theorem strict_offset (hx : x ∈ u.triangle.cell) (hn : u.weight x ≠ 0) :
    gridCoord m 0 x ∈ Ioo (u.i.val:ℝ) (u.i.val+1) ∧
    gridCoord m 1 x ∈ Ioo (u.j.val:ℝ) (u.j.val+1) := by
  obtain ⟨z,hz,rfl⟩ := hx
  obtain ⟨ha,hb,hc⟩ := (reference_iff _).mp hz
  rw [weight_map] at hn
  have h₀ := ha.lt_of_ne (left_ne_zero_of_mul hn).symm
  have h₁ := hb.lt_of_ne (right_ne_zero_of_mul hn).symm
  rw [horizontal_map,vertical_map]
  cases hu : u.upper <;> simp only [Bool.false_eq_true,if_false,if_true,mem_Ioo] <;>
    constructor <;> constructor <;> linarith

private theorem same_index {i j : Fin m} (hi : t ∈ Ioo (i.val:ℝ) (i.val+1))
    (hj : t ∈ Icc (j.val:ℝ) (j.val+1)) : i=j := by
  have h₁ : i.val < j.val+1 := by exact_mod_cast hi.1.trans_le hj.2
  have h₂ : j.val < i.val+1 := by exact_mod_cast hj.1.trans_lt hi.2
  exact Fin.ext (by omega)

/-- A nonzero value is supported on at most the two partners. -/
theorem same_pair (hx : x ∈ u.triangle.cell) (hy : x ∈ v.triangle.cell)
    (hn : u.weight x ≠ 0) : u.i=v.i ∧ u.j=v.j := by
  obtain ⟨hi,hj⟩ := strict_offset hx hn
  exact ⟨same_index hi ((v.closed x).mp hy 0),same_index hj ((v.closed x).mp hy 1)⟩

/-- The diagonal trace is zero on the boundary of the physical domain. -/
theorem weight_zero (hx : x ∈ u.triangle.cell) (hn : x ∉ box.region) : u.weight x=0 := by
  by_contra hc
  obtain ⟨hi,hj⟩ := strict_offset hx hc
  have h (i : Fin m) {t : ℝ} (h : t ∈ Ioo (i.val:ℝ) (i.val+1)) : t ∈ Ioo (0:ℝ) m :=
    ⟨lt_of_le_of_lt (Nat.cast_nonneg _) h.1,h.2.trans_le
      (by exact_mod_cast (show i.val+1 ≤ m from i.isLt))⟩
  exact hn ((strict_grid u.positive x).mpr ⟨h _ hi,h _ hj⟩)

end Tile

end CNSAV.Experiment
