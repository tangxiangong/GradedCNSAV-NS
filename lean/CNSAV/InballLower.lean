import CNSAV.DiameterBounds

/-! Lower singular value from a single inscribed ball. The argument is independent of the orientation of the cell. -/

namespace CNSAV.FEM
open Set Metric MeasureTheory Filter Domain
open scoped Topology RealInnerProductSpace
variable {Ω : Polygon} {T : Triangle} {n : ℕ} {h A κ r s : ℝ} {x y z : Plane}

/-- A ball of the specified radius inside a physical element.
The center need not be one of the interpolation nodes. -/
def Triangle.Inball (T : Triangle) (r : ℝ) := ∃ z, ball z r ⊆ T.cell

/-- A segment from the inball center in any physical direction
pulls back to a segment in the reference triangle. -/
theorem Triangle.Inball.width (hb : T.Inball r) (hr : 0 < r)
    (w : Plane) (hs : 0 < s) (he : s*‖T.frame w‖ < r) :
    s*‖w‖ ≤ diam reference := by
  obtain ⟨z,hz⟩ := hb
  obtain ⟨x,hx,rfl⟩ := hz (mem_ball_self hr)
  have h : T.map (x+s • w) ∈ ball (T.map x) r := by
    rw [mem_ball,dist_eq_norm,Triangle.map,Triangle.map,add_sub_add_right_eq_sub,
      map_add,add_sub_cancel_left,map_smul,norm_smul,Real.norm_of_nonneg hs.le]
    exact he
  obtain ⟨y,hy,ey⟩ := hz h
  rw [T.bijective.1 ey] at hy
  have hf := dist_le_diam_of_mem compact_reference.isBounded hy hx
  rwa [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hs.le] at hf

/-- An inball of radius r implies a lower bound in every reference
direction. The factor two allows an open inscribed ball. -/
theorem Triangle.Inball.lower (hb : T.Inball r) (hr : 0 < r) (w : Plane) :
    r*‖w‖ ≤ 2*diam reference*‖T.frame w‖ := by
  by_cases hw : w=0
  · simp [hw]
  have h := norm_pos_iff.mpr (show T.frame w ≠ 0 from
    fun he => hw (T.frame.injective (he.trans (map_zero _).symm)))
  have hp : 0 < r/(2*‖T.frame w‖) := by positivity
  have ha : r/(2*‖T.frame w‖)*‖T.frame w‖ < r := by
    calc
      _ = r/2 := by field_simp
      _ < _ := half_lt_self hr
  have hu := hb.width hr w hp ha
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hu
  linarith only [hu]

end CNSAV.FEM
