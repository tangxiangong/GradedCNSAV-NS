import CNSAV.KernelCalculus
import CNSAV.ShiftEnergy

/-! Both gradient estimates for convolution, with and without one input derivative. -/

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

/-- The L¹ cost of a gradient is measured by its two scalar components. -/
noncomputable def derivativeWeight (k : Plane → ℝ) :=
  weight (fun p => fderiv ℝ k p (axis 0))+weight (fun p => fderiv ℝ k p (axis 1))

/-- Kernel derivative weight is nonnegative. -/
theorem derivativeWeight_nonneg (k : Plane → ℝ) : 0 ≤ derivativeWeight k :=
  add_nonneg (integral_nonneg (fun _ => norm_nonneg _)) (integral_nonneg (fun _ => norm_nonneg _))

private theorem inserted_norm (j : Fin 2) (x : Whole Plane) :
    ‖(injectColumn j).compLp x‖ ≤ ‖x‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [(injectColumn j).coeFn_compLp x] with z h
  rw [h,injectColumn_norm]

variable (a : Kernel k)
include a

/-- Derivative of a convolution in the weak graph, expressed by its two
signed kernels. No differentiability of the input is required. -/
theorem Kernel.gradient_columns (x : Whole Plane) :
    a.mass x ∈ wholeFirst.space ∧ ‖wholeGradient (a.mass x)‖ ≤
      ‖(a.along (axis 0)).mass x‖+‖(a.along (axis 1)).mass x‖ := by
  let D (j : Fin 2) := (a.along (axis j)).mass x
  let H (j) := (injectColumn j).compLp (D j)
  have he : H 0+H 1 =ᵐ[volume] jacobian (convolve k x) := by
    filter_upwards [Lp.coeFn_add (H 0) (H 1),(injectColumn 0).coeFn_compLp (D 0),
      (injectColumn 1).coeFn_compLp (D 1),(a.along (axis 0)).mass_ae x,
      (a.along (axis 1)).mass_ae x] with t h h₁ h₂ h₃ h₄
    change D 0 t=_ at h₃
    change D 1 t=_ at h₄
    rw [h,Pi.add_apply,show H 0 t=_ from h₁,show H 1 t=_ from h₂,h₃,h₄]
    ext ⟨i,j⟩
    fin_cases j <;> simp [injectColumn_entry,a.derivative]
  have hg := classical_gradient (a.smoothing x) (a.mass_ae x) he
  refine ⟨⟨_,hg⟩,?_⟩
  rw [wholeGradient,whole_graph.eval hg]
  exact (norm_add_le _ _).trans (add_le_add (inserted_norm _ _) (inserted_norm _ _))

/-- The smoothed field is in H¹ for arbitrary input in L².
The constant is explicitly the sum of the two kernel derivative masses. -/
theorem Kernel.gradient (x : Whole Plane) :
    a.mass x ∈ wholeFirst.space ∧ ‖wholeGradient (a.mass x)‖ ≤ derivativeWeight k*‖x‖ := by
  obtain ⟨hx,hg⟩ := a.gradient_columns x
  rw [derivativeWeight,add_mul]
  exact ⟨hx,hg.trans (add_le_add ((a.along _).bound _) ((a.along _).bound _))⟩

/-- Commutation in mass with the full weak derivative. -/
theorem Kernel.commute (hx : x ∈ wholeFirst.space) :
    wholeGradient (a.mass x)=a.mass (wholeGradient x) := by
  apply whole_graph.eval
  apply classical_gradient (a.smoothing _) (a.mass_ae _)
  rw [a.move_derivative hx]
  exact a.mass_ae _

/-- If the input is in H¹, the estimate only costs the kernel mass. -/
theorem Kernel.first (hx : x ∈ wholeFirst.space) :
    wholeFirst.size (a.mass x) ≤ weight k*wholeFirst.size x := by
  change ‖a.mass x‖+‖wholeGradient (a.mass x)‖ ≤ weight k*(‖x‖+‖wholeGradient x‖)
  rw [a.commute hx,mul_add]
  exact add_le_add (a.bound _) (a.bound _)

end CNSAV.Domain
