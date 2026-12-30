import CNSAV.Directional
import Mathlib.Analysis.Calculus.MeanValue

/-! Pointwise Lipschitz bound from the essential gradient supremum of a smooth test. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {n k : ℕ} {h A κ C : ℝ} {mesh : Triangulation Ω n h A}
variable {f p : Plane → Plane} {M : ℝ} {T : Triangle}

/-- Almost everywhere estimate with the real-valued essential supremum. -/
theorem sup_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : Mass Ω E} (hv : v ∈ finiteAt Ω E 0) :
    ∀ᵐ x ∂volume, ‖rep v x‖ ≤ normAt 0 v := by
  have he := enorm_ae_le_eLpNormEssSup v (area Ω)
  have hf : eLpNormEssSup v (area Ω) ≠ ⊤ := (sup_mem hv).2.ne
  filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).mp he] with x hx
  by_cases hu : x ∈ Ω.region
  · rw [rep,indicator_of_mem hu,normAt,index_zero,eLpNorm_exponent_top]
    simpa using ENNReal.toReal_mono hf (hx hu)
  · rw [rep,indicator_of_notMem hu,norm_zero]
    exact normAt_nonneg _ _

/-- The matrix action of a Jacobian is the actual derivative. -/
theorem jacobian_action (f : Plane → Plane) (x z : Plane) :
    multiply z (jacobian f x)=fderiv ℝ f x z := by
  have h := congrArg (fderiv ℝ f x) (axis_expansion z)
  rw [map_add,map_smul,map_smul] at h
  exact h

/-- The operator norm of the classical derivative is dominated
by the Frobenius norm. -/
theorem jacobian_op (f : Plane → Plane) (x : Plane) :
    ‖fderiv ℝ f x‖ ≤ ‖jacobian f x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro z
  rw [← jacobian_action,mul_comm]
  exact multiply_bound _ _

/-- On a smooth compact test, the essential supremum bounds the
derivative at every point, including vertices and edges. -/
theorem Test.point_gradient (hf : Test Ω f) (x : Plane) :
    ‖fderiv ℝ f x‖ ≤ normAt 0 (Domain.grad Ω hf.mass) := by
  rw [hf.grad]
  let C := normAt 0 hf.jacobian.mass
  have he : (fun y => max ‖Domain.jacobian f y‖ C) =ᵐ[volume] (fun _ => C) := by
    filter_upwards [sup_ae (hf.jacobian.finite 0),hf.jacobian.representative] with y hy h
    exact max_eq_right (h ▸ hy : ‖Domain.jacobian f y‖ ≤ C)
  have hi := Measure.eq_of_ae_eq he (hf.jacobian.smooth.continuous.norm.max continuous_const)
    continuous_const
  exact (jacobian_op f x).trans ((le_max_left _ C).trans_eq (congrFun hi x))

/-- Point differences of a compact smooth representative controlled
by the essential gradient supremum. -/
theorem Test.lipschitz (hf : Test Ω f) (x y : Plane) :
    ‖f x-f y‖ ≤ normAt 0 (Domain.grad Ω hf.mass)*‖x-y‖ :=
  Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hf.smooth.differentiable (by simp) x) (fun x _ => hf.point_gradient x)
    (convex_univ : Convex ℝ (Set.univ : Set Plane)) (mem_univ y) (mem_univ x)

end CNSAV.Domain
