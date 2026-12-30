import CNSAV.PlaneMass
import CNSAV.GradientClass
import CNSAV.ClassicalTest

/-! The full distributional gradient on L² of the plane. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ} {hs : strong Ω ≤ bounded Ω}
variable {x y z : Whole Plane} {G H : Whole Tensor} {φ : Plane → ℝ} {f : Plane → Plane}
variable {ι : Type*} [Fintype ι]

/-- Coordinate functions of plane mass classes are locally integrable. -/
theorem coordinate_local (x : Whole (EuclideanSpace ℝ ι)) (i : ι) :
    LocallyIntegrable (fun t => x t i) volume :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp x).locallyIntegrable (by norm_num)

private theorem component_combo (x y : Whole (EuclideanSpace ℝ ι)) (i : ι) (a : ℝ)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    (∫ t, φ t*(x+a • y) t i)=(∫ t, φ t*x t i)+a*(∫ t, φ t*y t i) := by
  have h (x : Whole (EuclideanSpace ℝ ι)) : Integrable (fun t => φ t*x t i) :=
    (coordinate_local x i).integrable_smul_left_of_hasCompactSupport hφ hc
  rw [← integral_const_mul,← integral_add (h _) ((h _).const_mul _)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add x (a • y),Lp.coeFn_smul a y] with t ht hy
  simp only [Pi.add_apply,Pi.smul_apply] at ht hy
  rw [ht,hy,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  ring

/-- Distributional equations for the four full-plane gradient entries. -/
def WholeGrad (x : Whole Plane) (G : Whole Tensor) :=
  ∀ i j, Partial univ (axis j) (fun z => x z i) (fun z => G z (i,j))

private theorem component_zero (i : ι) (φ : Plane → ℝ) :
    (∫ t, φ t*(0 : Whole (EuclideanSpace ℝ ι)) t i)=0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ ι) 2 (volume : Measure Plane)] with t ht
  rw [ht,Pi.zero_apply,PiLp.zero_apply,mul_zero,Pi.zero_apply]

/-- Linearity and uniqueness on the plane, using smooth compact tests
and local integrability on the unbounded domain. -/
theorem whole_graph : Graph WholeGrad := by
  constructor
  · intro i j φ _
    rw [component_zero,component_zero,neg_zero]
  · intro x y G H hx hy a i j φ hφ
    have hd : Continuous (fun z => fderiv ℝ φ z (axis j)) :=
      (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
    rw [component_combo _ _ _ _ hφ.1.continuous hφ.2.1,
      component_combo _ _ _ _ hd (hφ.2.1.fderiv_apply ℝ _),hx i j φ hφ,hy i j φ hφ]
    ring
  · intro x G H hx hy
    have he (i j) : ∀ᵐ z ∂volume, G z (i,j)=H z (i,j) := by
      apply ae_eq_of_integral_contDiff_smul_eq (coordinate_local G (i,j))
        (coordinate_local H (i,j))
      intro φ hφ hc
      have ht : TestOn univ φ := ⟨hφ,hc,subset_univ _⟩
      exact (hx _ _ _ ht).trans (hy _ _ _ ht).symm
    apply Lp.ext
    filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (he i))] with z hz
    ext ⟨i,j⟩
    exact hz i j

/-- The linear gradient, evaluated only on its natural L² domain. -/
noncomputable def wholeGradient := whole_graph.map

/-- Whole-plane H¹, with the sum norm used on the polygon. -/
noncomputable def wholeFirst : ClassNorm (Whole Plane) where
  space := whole_graph.domain
  size x := ‖x‖+‖wholeGradient x‖
  nonneg _ := by positivity
  add x _ y _ := by
    rw [map_add,add_add_add_comm ‖x‖]
    exact add_le_add (norm_add_le _ _) (norm_add_le _ _)
  neg x _ := by simp
  zero := by simp

/-- Whole-plane weak partial derivative in the jth direction. -/
noncomputable def wholePartial (j : Fin 2) : Whole Plane →ₗ[ℝ] Whole Plane :=
  ((columnMap j).compLpₗ 2 volume).comp wholeGradient

/-- The full-plane order-r class in the intrinsic difference norm. -/
noncomputable def wholeLow (r : ℝ) := fractionalClass Plane volume r

/-- Full-plane order 1+r via the weak gradient and its differences. -/
noncomputable def wholeHigh (r : ℝ) := gradientClass wholeFirst.space wholeGradient r

end CNSAV.Domain
