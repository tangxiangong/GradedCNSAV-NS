import CNSAV.FaceInterior

/-! A single diameter and a uniform shape coefficient for any nonempty finite list of affine triangles. -/

namespace CNSAV.FEM
open Set Metric MeasureTheory Filter Domain
open scoped Topology RealInnerProductSpace
namespace Fan

variable {Ω : Polygon} {S E F K : Set Plane} {u v w x y z c p q : Plane}
    {a b d s t : ℝ} {L H : Plane →L[ℝ] ℝ} {T U : Triangle} {i j : Fin 2}

/-- A genuine edge gives strictly positive diameter. -/
theorem positive (T : Triangle) : 0 < diam T.cell := by
  have hn : (0:Plane) ≠ axis 0 := by
    intro h
    have he := congrArg (fun x : Plane => x 0) h
    simp [axis] at he
  have hi : (0:Plane) ∈ vertices := by simp [vertices]
  have hj : axis 0 ∈ vertices := by simp [vertices,axis]
  exact (dist_pos.mpr (T.bijective.1.ne hn)).trans_le
    (dist_le_diam_of_mem T.compact.isBounded (vertex_mem (mem_image_of_mem T.map hi))
      (vertex_mem (mem_image_of_mem T.map hj)))

/-- The norm of the inverse frame supplies the lower singular-value bound. -/
theorem shape (T : Triangle) (ha : 0 < a) : ∀ᶠ b in atTop, T.Shape a b := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (a*‖T.frame.symm.toContinuousLinearMap‖),
    eventually_ge_atTop (‖T.frame.toContinuousLinearMap‖/a),
    eventually_ge_atTop (T.jac/a^2)] with b h h₀ h₁ h₂
  have hb := zero_lt_one.trans_le h
  refine ⟨ha,h,?_,?_,(div_le_iff₀ (by positivity)).mp h₂⟩
  · intro x y
    have hm := T.frame.symm.toContinuousLinearMap.le_opNorm (T.frame (x-y))
    rw [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply] at hm
    rw [Triangle.map,Triangle.map,add_sub_add_right_eq_sub,← map_sub,div_mul_eq_mul_div,
      div_le_iff₀ hb]
    exact (mul_le_mul_of_nonneg_left hm ha.le).trans (by
      rw [← mul_assoc,mul_comm _ b]; exact mul_le_mul_of_nonneg_right h₀ (norm_nonneg _))
  · intro x y
    rw [Triangle.map,Triangle.map,add_sub_add_right_eq_sub,← map_sub]
    exact (T.frame.toContinuousLinearMap.le_opNorm (x-y)).trans
      (mul_le_mul_of_nonneg_right ((div_le_iff₀ ha).mp h₁) (norm_nonneg _))

/-- For a finite nonempty family, the scale is the attained maximum of
the diameters, and one bound applies to all three inequalities. -/
theorem common_shape {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → Triangle) :
    ∃ a b : ℝ, 1 ≤ b ∧ (∀ i, diam (f i).cell ≤ a) ∧
      (∃ i, diam (f i).cell=a) ∧ ∀ i, (f i).Shape a b := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => diam (f i).cell)
    Finset.univ_nonempty
  obtain ⟨b,hb,hg⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (eventually_all.mpr fun j => shape (f j) (positive (f i)))).exists
  exact ⟨_,b,hb,fun j => hi j (Finset.mem_univ j),⟨i,rfl⟩,hg⟩

end Fan

end CNSAV.FEM
