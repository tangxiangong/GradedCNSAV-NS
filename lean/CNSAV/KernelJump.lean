import CNSAV.KernelDifference

/-! The error of unit-scale mollification controlled by the intrinsic fractional difference integral. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ} {hs : strong Ω ≤ bounded Ω}
variable {x y z : Whole Plane} {G H : Whole Tensor} {φ : Plane → ℝ} {f : Plane → Plane}
variable {c t : Plane} {s d : ℝ} {B : Radii Ω}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {k l : Plane → ℝ} {X Y : Whole E}
variable {M : ℝ}

/-- The fixed bump has a finite supremum independent of all
discretization parameters. -/
theorem density_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ p, ‖density p‖ ≤ M := by
  obtain ⟨M,hM⟩ := unit_density.compact.exists_bound_of_continuous unit_density.smooth.continuous
  exact ⟨M,(norm_nonneg _).trans (hM 0),hM⟩

omit [NormedSpace ℝ E] in
/-- On the unit support the unweighted difference is dominated by
the fractional one. At the diagonal both differences vanish. -/
theorem density_jump (hr : 0 < r) (hM : ∀ p, ‖density p‖ ≤ M)
    (X : Whole E) (z p : Plane) :
    ‖density p‖*‖X z-X (z-p)‖^2 ≤ M*differences r X (z,z-p) := by
  have h₀ := (norm_nonneg _).trans (hM 0)
  by_cases he : density p=0
  · rw [he,norm_zero,zero_mul]
    unfold differences
    positivity
  have hp := unit_density.radius _ he
  unfold differences
  dsimp only
  rw [sub_sub_cancel]
  by_cases h : p=0
  · simp [h]
  have ht := norm_pos_iff.mpr h
  exact mul_le_mul (hM _) (le_div_iff₀ (by positivity) |>.mpr
    (mul_le_of_le_one_right (sq_nonneg _) (Real.rpow_le_one (norm_nonneg _) hp
      (by positivity)))) (sq_nonneg _) h₀

/-- Pointwise comparison at all points with an integrable slice of
the fractional energy. The substitution is reflection about z/2. -/
theorem point_error [CompleteSpace E] (hr : 0 < r) (hM : ∀ p, ‖density p‖ ≤ M)
    (X : Whole E) (z : Plane) (hz : Integrable (fun y => differences r X (z,y))) :
    ‖X z-convolve density X z‖^2 ≤ M*∫ y, differences r X (z,y) := by
  have h₁ : MeasurePreserving (fun p => z-p) volume volume := by
    simp only [sub_eq_add_neg]
    exact (measurePreserving_add_left volume z).comp (Measure.measurePreserving_neg volume)
  have h₂ : Integrable (fun p => M*differences r X (z,z-p)) :=
    (h₁.integrable_comp_of_integrable hz).const_mul _
  let F (p : Plane) := X z-X (z-p)
  have hb : Integrable (fun p => ‖density p‖*‖F p‖^2) := by
    have hF : StronglyMeasurable F := (stronglyMeasurable_const).sub
      ((Lp.stronglyMeasurable X).comp_measurable h₁.measurable)
    refine Integrable.mono' h₂ (unit_density.smooth.continuous.stronglyMeasurable.norm.mul
      (hF.norm.pow _)).aestronglyMeasurable ?_
    filter_upwards with p
    rw [Real.norm_of_nonneg (by positivity)]
    exact density_jump hr hM X z p
  have hi : Integrable (fun p => density p • F p) := by
    simp only [F,smul_sub]
    exact (unit_density.integrable.smul_const _).sub (unit_density.at_point X z)
  have hw := weighted_square (u := F) unit_density.integrable hi hb
  have he : (∫ p, ‖density p‖)=1 := unit_density.weight_one
  rw [he,one_mul] at hw
  rw [← unit_density.difference_integral X z]
  refine hw.trans ((integral_mono hb h₂ (density_jump hr hM X z)).trans_eq ?_)
  rw [integral_const_mul,integral_sub_left_eq_self (fun y => differences r X (z,y)) volume z]

end CNSAV.Domain
