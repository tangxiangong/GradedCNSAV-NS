import CNSAV.Lattice
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.SpecificLimits.Basic

/-! All triangles have the same exact diameter and a common bound on shape regularity. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
variable {i j k m n : ℕ} {x y z : Plane} {r s t a b c : ℝ} {φ ψ : Plane → ℝ}
    {T : Triangle} {Ω : Polygon}
namespace Tile
variable {u v : Tile m} {l : Fin 3}

open scoped Pointwise

/-- Diameter of one unscaled physical triangle. -/
noncomputable def baseDiameter := Metric.diam (F '' reference)

/-- Nondegeneracy of the fixed reference image. -/
theorem base_pos : 0 < baseDiameter := by
  have hi : (0:Plane) ∈ reference := (reference_iff _).mpr (by simp)
  have hj : axis 0 ∈ reference := (reference_iff _).mpr (by simp [axis])
  have hn : (0:Plane) ≠ axis 0 := by
    intro h
    have ht := congrArg (fun x : Plane => x 0) h
    simp [axis] at ht
  exact lt_of_lt_of_le (dist_pos.mpr (F.injective.ne hn))
    (Metric.dist_le_diam_of_mem (compact_reference.image F.continuous).isBounded
      (mem_image_of_mem F hi) (mem_image_of_mem F hj))

/-- Physical mesh size at subdivision count `m`. -/
noncomputable def size (m : ℕ) := (m:ℝ)⁻¹*baseDiameter

/-- Mesh sizes tend to zero independently of any temporal grid. -/
theorem size_limit : Tendsto size atTop (𝓝 0) := by
  simpa [size,one_div] using tendsto_one_div_atTop_nhds_zero_nat.mul_const baseDiameter

/-- The image is a translate of a signed dilate of the fixed triangle. -/
theorem diameter (u : Tile m) : Metric.diam u.triangle.cell=size m := by
  have he : u.triangle.cell=(fun z => z+F u.origin) '' (u.step • (F '' reference)) := by
    have h (x : Plane) : u.triangle.map x=u.step • F x+F u.origin := by
      rw [triangle,Triangle.map,slant_frame]
      rfl
    rw [Triangle.cell,show u.triangle.map=(fun z => z+F u.origin) ∘
      (fun z => u.step • z) ∘ F from funext h,image_comp,image_comp]
    rfl
  rw [he,(isometry_add_right _).diam_image,diam_smul₀,Real.norm_eq_abs,u.abs_step]
  rfl

/-- One shape bound for all the meshes and both orientations. -/
noncomputable def shapeBound :=
  max 1 (max (baseDiameter*‖F.symm.toContinuousLinearMap‖)
    (max (‖F.toContinuousLinearMap‖/baseDiameter) ((752/25)/baseDiameter^2)))

/-- Normalization of the shape bound. -/
theorem shape_one : 1 ≤ shapeBound := le_max_left _ _

/-- Uniform distortion, inverse distortion and Jacobian bounds
with the true diameter in the scale slot. -/
theorem regular (u : Tile m) : u.triangle.Shape (size m) shapeBound := by
  have ha : 0 < shapeBound := zero_lt_one.trans_le shape_one
  have hd := base_pos
  have hm := u.scale_pos
  have h₁ : baseDiameter*‖F.symm.toContinuousLinearMap‖ ≤ shapeBound :=
    (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : ‖F.toContinuousLinearMap‖ ≤ shapeBound*baseDiameter :=
    (div_le_iff₀ hd).mp ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have h₃ : (752:ℝ)/25 ≤ shapeBound*baseDiameter^2 :=
    (div_le_iff₀ (sq_pos_of_pos hd)).mp
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have he (x y : Plane) :
      ‖u.triangle.map x-u.triangle.map y‖=(m:ℝ)⁻¹*‖F (x-y)‖ := by
    rw [Triangle.map,Triangle.map,add_sub_add_right_eq_sub,← map_sub,triangle,
      slant_frame,norm_smul,Real.norm_eq_abs,u.abs_step]
  refine ⟨by unfold size; positivity,shape_one,?_,?_,?_⟩
  · intro x y
    have hh : ‖x-y‖ ≤ ‖F.symm.toContinuousLinearMap‖*‖F (x-y)‖ := by
      simpa using F.symm.toContinuousLinearMap.le_opNorm (F (x-y))
    rw [he,div_mul_eq_mul_div,div_le_iff₀ ha,size]
    calc
      _ ≤ (m:ℝ)⁻¹*baseDiameter*(‖F.symm.toContinuousLinearMap‖*‖F (x-y)‖) := by gcongr
      _ = (m:ℝ)⁻¹*‖F (x-y)‖*(baseDiameter*‖F.symm.toContinuousLinearMap‖) := by ring
      _ ≤ _ := by gcongr
  · intro x y
    rw [he,size]
    apply (mul_le_mul_of_nonneg_left (F.toContinuousLinearMap.le_opNorm (x-y))
      (by positivity : 0 ≤ (m:ℝ)⁻¹)).trans
    calc
      _ ≤ (m:ℝ)⁻¹*(shapeBound*baseDiameter*‖x-y‖) := by gcongr
      _ = _ := by ring
  · rw [triangle,slant_jac,← sq_abs u.step,u.abs_step,size]
    exact (mul_le_mul_of_nonneg_right h₃ (sq_nonneg _)).trans_eq (by ring)

end Tile

end CNSAV.Experiment
