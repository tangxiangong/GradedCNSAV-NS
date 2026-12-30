import CNSAV.LocalizedLoad

/-! Fixed initial data for which a family of uniformly H¹
bounded compact solenoidal tests sees an unbounded convection load.
There is no dependence on a time or a finite element mesh. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {A : ℝ} {x y z : Velocity Ω} {K : Velocity Ω →L[ℝ] Velocity Ω}
variable {a : ℝ} {Z : ℕ → Velocity Ω}

/-- The spatial properties needed at the unpredicted first step.
The tests themselves, unlike the datum, have bounded gradients. -/
structure Obstruction (x : Velocity Ω) (Z : ℕ → Velocity Ω) (a : ℝ) : Prop where
  /-- Continuous solenoidal initial value. -/
  datum : x ∈ free Ω
  /-- Prescribed mass restriction for the scalar jump estimate. -/
  small : ‖x‖ < a/4
  /-- Compact support strictly inside Ω, with smooth representatives. -/
  smooth : ∀ n, Z n ∈ core Ω Plane
  /-- Full continuous constraint on the tests. -/
  constraint : ∀ n, Z n ∈ free Ω
  /-- A common H¹ bound for the whole test sequence. -/
  bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ n, firstNorm (Z n) ≤ C
  /-- A fixed positive pairing for the velocity contradiction. -/
  positive : 0 < weakLoad x x (Z 0)
  /-- Arbitrarily large weak loads for the scalar obstruction. -/
  growth : Tendsto (fun j => weakLoad x x (Z j)) atTop atTop

/-- The two profiles and the disjoint disks produce one fixed
square-integrable initial velocity for each prescribed mass cap. -/
theorem obstruction (hd : TraceDensity Ω) (ha : 0 < a) :
    ∃ x : Velocity Ω, ∃ Z, Obstruction x Z a := by
  obtain ⟨B⟩ := Ω.radii
  obtain ⟨f,k,hf,hk,hp⟩ := positive_profiles
  let scale := (a/4)/(1+‖hf.series B‖)
  have hl : 0 < scale := by unfold scale; positivity
  refine ⟨scale • hf.series B,hk.disk B,(free Ω).smul_mem _ (hf.series_free B hd),?_,
    fun n => (hk.test (radius_pos B n) (disk_inside B n)).member,
    fun n => hk.free (radius_pos B n) (disk_inside B n) hd,?_,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos hl]
    exact (mul_lt_mul_of_pos_left (lt_add_of_pos_left _ zero_lt_one) hl).trans_eq
      (div_mul_cancel₀ (a/4) (by positivity : 1+‖hf.series B‖ ≠ 0))
  · exact ⟨_,le_max_left 1 (B.a*planeSize k+planeSize (jacobian k)),
      fun n => (hk.test_uniform B n).trans (le_max_right _ _)⟩
  · rw [hf.series_pair B hk hd]
    exact mul_pos (mul_pos (pow_pos hl 2) hp)
      (div_pos (pow_pos (amplitude_pos 0) 2) (radius_pos B 0))
  · simp_rw [hf.series_pair B hk hd]
    exact (disk_growth B).const_mul_atTop (mul_pos (pow_pos hl 2) hp)

end CNSAV.Domain
