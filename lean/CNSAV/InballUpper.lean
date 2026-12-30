import CNSAV.InballLower

/-! Recover a uniform inball and a diameter lower bound from the affine shape inequalities. -/

namespace CNSAV.FEM
open Set Metric MeasureTheory Filter Domain
open scoped Topology RealInnerProductSpace
variable {Ω : Polygon} {T : Triangle} {n : ℕ} {h A κ r s : ℝ} {x y z : Plane}

/-- A fixed open ball strictly inside the unit reference triangle. -/
theorem reference_ball : ball (!₂[1/4,1/4] : Plane) (1/8) ⊆ reference := by
  intro x hx
  rw [mem_ball,dist_eq_norm] at hx
  have hi (i : Fin 2) : |x i-1/4| < 1/8 := by
    have hb := (PiLp.norm_apply_le _ i).trans_lt hx
    fin_cases i <;> simpa [Real.norm_eq_abs] using hb
  obtain ⟨h₀,h₁⟩ := abs_lt.mp (hi 0)
  obtain ⟨h₂,h₃⟩ := abs_lt.mp (hi 1)
  exact (reference_iff _).mpr ⟨by linarith,by linarith,by linarith⟩

/-- The physical ball has a uniform radius proportional to the
family scale, with no loss from anisotropic changes of coordinates. -/
theorem Triangle.Shape.inball (p : T.Shape h A) : T.Inball (h/(8*A)) := by
  have hA := zero_lt_one.trans_le p.one
  have hh := p.pos
  let c : Plane := !₂[1/4,1/4]
  refine ⟨T.map c,?_⟩
  intro y hy
  obtain ⟨x,rfl⟩ := T.bijective.2 y
  rw [mem_ball,dist_eq_norm] at hy
  refine ⟨x,reference_ball ?_,rfl⟩
  change x ∈ ball c (1/8)
  rw [mem_ball,dist_eq_norm]
  apply lt_of_mul_lt_mul_left _ (div_pos hh hA).le
  exact (p.lower x c).trans_lt (hy.trans_eq (by ring))

/-- A reference edge of unit length gives the corresponding
diameter lower bound for every element of the mesh. -/
theorem Triangle.Shape.diameter_lower (p : T.Shape h A) : h/A ≤ diam T.cell := by
  have ha : axis 0 ∈ reference := by simp [reference_iff,axis]
  have hb : (0:Plane) ∈ reference := by simp [reference_iff]
  have he := dist_le_diam_of_mem T.compact.isBounded
    (mem_image_of_mem T.map ha) (mem_image_of_mem T.map hb)
  rw [dist_eq_norm] at he
  simpa [axis,EuclideanSpace.norm_single] using (p.lower (axis 0) 0).trans he

end CNSAV.FEM
