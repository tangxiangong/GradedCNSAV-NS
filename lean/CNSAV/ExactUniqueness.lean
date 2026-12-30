import CNSAV.ContinuumEnergy

/-! Uniqueness through t=0 without a differential inequality with a singular coefficient at the initial point. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {x : Velocity Ω} {T C : ℝ} {f g : ℝ → Velocity Ω}

/-- Exact velocities agreeing at the initial point coincide on the
closed interval. The derivative of kinetic energy provides the
integrating factor, so no time regularity is imposed at zero. -/
theorem Solution.unique (a : Solution x T f) (b : Solution x T g)
    (hs : strong Ω ≤ bounded Ω) (four : Gagliardo Ω (1/2) C) : EqOn f g (Icc 0 T) := by
  let ζ (s : ℝ) := Real.exp ((C^4/2)*‖f s‖^2)
  let F (s : ℝ) := ζ s*‖f s-g s‖^2
  have hc : ContinuousOn F (Icc 0 T) :=
    (continuousOn_const.mul (a.continuous.norm.pow 2)).rexp.mul
      ((a.continuous.sub b.continuous).norm.pow 2)
  have hd (s) (ht : s ∈ Ioo (0:ℝ) T) : ∃ y, HasDerivAt F y s ∧ y ≤ 0 := by
    obtain ⟨d,he,h⟩ := a.compare b hs four ht
    have hp := ((a.kinetic hs ht).const_mul (C^4/2)).exp
    refine ⟨_,hp.mul he,?_⟩
    have h₁ : 0 < ζ s := Real.exp_pos _
    change ζ s*(C^4/2*(-2*‖grad Ω (f s)‖^2))*‖f s-g s‖^2+ζ s*d ≤ 0
    linarith only [mul_le_mul_of_nonneg_left h h₁.le]
  have hm : AntitoneOn F (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc
    · rw [interior_Icc]
      intro s ht
      obtain ⟨_,he,_⟩ := hd s ht
      exact he.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s ht
      obtain ⟨_,he,h⟩ := hd s ht
      rwa [he.deriv]
  intro s ht
  have h := hm (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  have h₀ : F 0=0 := by simp [F,a.initial,b.initial]
  rw [h₀] at h
  have hp : 0 < ζ s := Real.exp_pos _
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by
    have hh := nonpos_of_mul_nonpos_right (show ζ s*‖f s-g s‖^2 ≤ 0 from h) hp
    nlinarith only [hh]))

end CNSAV.Domain
