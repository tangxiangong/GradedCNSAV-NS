import CNSAV.LatticeStrips

/-! Exact coverage including the boundary edges, corners and all mesh lines. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
variable {i j k m n : ℕ} {x y z : Plane} {r s t a b c : ℝ} {φ ψ : Plane → ℝ}
    {T : Triangle} {Ω : Polygon}
namespace Tile
variable {u v : Tile m} {l : Fin 3}

/-- Closed parameter range in grid units. -/
theorem bounds (hm : 0 < m) (x : Plane) :
    x ∈ closedBox ↔ gridCoord m 0 x ∈ Icc (0:ℝ) m ∧ gridCoord m 1 x ∈ Icc (0:ℝ) m := by
  obtain ⟨z,rfl⟩ := F.surjective x
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have h (t : ℝ) : (m:ℝ)*t ∈ Icc (0:ℝ) m ↔ t ∈ Icc 0 1 := by
    rw [mem_Icc,mem_Icc,mul_nonneg_iff_of_pos_left hp]
    exact and_congr_right fun _ => (mul_le_iff_le_one_right hp)
  rw [closedBox,F.injective.mem_set_image,square_iff,gridCoord_apply,gridCoord_apply,
    F.symm_apply_apply,h,h]

/-- Every triangle is inside the closed parallelogram. -/
theorem subset_box (u : Tile m) : u.triangle.cell ⊆ closedBox := by
  intro x hx
  have h (i : Fin m) {t : ℝ} (ht : t ∈ Icc (i.val:ℝ) (i.val+1)) :
      t ∈ Icc (0:ℝ) m := by
    exact ⟨le_trans (Nat.cast_nonneg _) ht.1,ht.2.trans
      (by exact_mod_cast (show i.val+1 ≤ m from i.isLt))⟩
  exact (bounds u.positive x).mpr
    ⟨h u.i ((u.closed _).mp hx 0),h u.j ((u.closed _).mp hx 1)⟩

private theorem unit_interval (hm : 0 < m) (h : t ∈ Icc (0:ℝ) m) :
    ∃ i : Fin m, t ∈ Icc (i.val:ℝ) (i.val+1) := by
  rcases h.2.eq_or_lt with ht|ht
  · refine ⟨⟨m-1,by omega⟩,?_⟩
    rw [ht,mem_Icc]
    dsimp
    exact ⟨by exact_mod_cast (show m-1 ≤ m by omega),
      by exact_mod_cast (show m ≤ m-1+1 by omega)⟩
  · exact ⟨⟨⌊t⌋₊,Nat.floor_lt h.1 |>.mpr ht⟩,Nat.floor_le h.1,(Nat.lt_floor_add_one _).le⟩

/-- The diagonal separates the two choices of orientation in each
box, and the entire dividing line belongs to both closed cells. -/
theorem cover (hm : 0 < m) (hx : x ∈ closedBox) : ∃ u : Tile m, x ∈ u.triangle.cell := by
  obtain ⟨h₀,h₁⟩ := (bounds hm x).mp hx
  obtain ⟨i,hi⟩ := unit_interval hm h₀
  obtain ⟨j,hj⟩ := unit_interval hm h₁
  rcases le_total (gridCoord m 0 x+gridCoord m 1 x) ((i.val:ℝ)+j.val+1) with h|h
  · refine ⟨⟨i,j,false⟩,(closed _ _).mpr ?_⟩
    intro l
    fin_cases l
    · exact hi
    · exact hj
    · simp [line,floor]
      exact ⟨add_le_add hi.1 hj.1,h⟩
  · refine ⟨⟨i,j,true⟩,(closed _ _).mpr ?_⟩
    intro l
    fin_cases l
    · exact hi
    · exact hj
    · simp [line,floor]
      exact ⟨h,by linarith only [hi.2,hj.2]⟩

end Tile

end CNSAV.Experiment
