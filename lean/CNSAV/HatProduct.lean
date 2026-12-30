import CNSAV.HatParts
import CNSAV.SimplexDerivative

/-! Product of the two hats on the reference square and its two weak partial derivatives. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
variable {i j k m n : ℕ} {x y z : Plane} {r s t a b c : ℝ} {φ ψ : Plane → ℝ}
    {T : Triangle} {Ω : Polygon}
variable {d : ℝ} {p q : ℝ → ℝ}

/-- Product of the two piecewise affine hats in parameter coordinates. -/
noncomputable def hat (x : Plane) := horizontal.value (x 0)*vertical.value (x 1)

/-- Select the correct one-dimensional hat for each direction. -/
noncomputable def knots (i : Fin 2) := if i=0 then horizontal else vertical

/-- Weak derivative representative in one coordinate, before the physical change. -/
noncomputable def hatRow (i : Fin 2) (x : Plane) :=
  (knots i).slope (x i)*(knots (1-i)).value (x (1-i))

/-- Continuity of the physical coordinate projections. -/
theorem project_continuous (i : Fin 2) : Continuous (fun z : Plane => z i) :=
  (EuclideanSpace.proj i).continuous

/-- Continuity on the plane includes the knot lines. -/
theorem hat_continuous : Continuous hat :=
  (horizontal.continuous.comp (project_continuous 0)).mul
    (vertical.continuous.comp (project_continuous 1))

/-- Bounded slopes give L² integrability of the derivative times
any continuous scalar weight on a compact cell or domain. -/
theorem row_mem {K : Set Plane} {f : Plane → Plane}
    (hK : IsCompact K) (hf : Continuous f) (hp : Continuous ψ) (i : Fin 2) :
    MemLp (fun z => ψ z*hatRow i (f z)) 2 (volume.restrict (interior K)) := by
  let h := knots i
  let c := ‖(h.b-h.a)⁻¹‖+‖(h.c-h.b)⁻¹‖
  let w := fun z => (knots (1-i)).value (f z (1-i))
  have hw : Continuous w :=
    (knots (1-i)).continuous.comp ((project_continuous _).comp hf)
  have hg : Measurable (fun z => h.slope (f z i)) :=
    h.measurable.comp ((project_continuous i).comp hf).measurable
  refine (compact_mass hK (hp.norm.mul ((continuous_const (y := c)).mul hw.norm))).mono'
    (hp.measurable.mul (hg.mul hw.measurable)).aestronglyMeasurable ?_
  apply Eventually.of_forall
  intro z
  rw [hatRow,norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (h.slope_bound _) (norm_nonneg _)) (norm_nonneg _)

/-- For either axis the transverse coordinate is held fixed. -/
theorem hat_slice (i : Fin 2) (x y : ℝ) :
    hat (slice i x y)=(knots i).value y*(knots (1-i)).value x ∧
    hatRow i (slice i x y)=(knots i).slope y*(knots (1-i)).value x := by
  fin_cases i <;> simp [hat,hatRow,slice,knots,mul_comm]

/-- Cartesian Fubini on the open parameter square, for integrable fields. -/
theorem square_slices (h : IntegrableOn φ (interior unitSquare)) (i : Fin 2) :
    (∫ z in interior unitSquare, φ z)=∫ x in Ioo (0:ℝ) 1, ∫ y in Ioo (0:ℝ) 1, φ (slice i x y) := by
  apply slice_integral i _ _ (fun _ => 0) (fun _ => 1) isOpen_interior.measurableSet h
  intro x y
  fin_cases i <;> simp [slice,square_open,and_comm]

end CNSAV.Experiment
