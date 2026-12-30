import CNSAV.ZoomTest
import CNSAV.ScaledMass
import CNSAV.WholeGradient

/-! Distributional chain rule for dilation and invariance of the two-dimensional energy. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ} {hs : strong Ω ≤ bounded Ω}
variable {x y z : Whole Plane} {G H : Whole Tensor} {φ : Plane → ℝ} {f : Plane → Plane}
variable {c t : Plane} {s d : ℝ} {B : Radii Ω}

/-- Test the dilated scalar field by pulling the test back through the
inverse change of variables. Both Jacobians are identical. -/
theorem zoom_partial {f g : Plane → ℝ} (c : Plane) (hp : 0 < s)
    (a : Partial univ t f g) (hf : StronglyMeasurable f) (hg : StronglyMeasurable g) :
    Partial univ t (f ∘ zoom c s) (s • (g ∘ zoom c s)) := by
  intro φ hφ
  let ψ := φ ∘ zoom c s⁻¹
  have hψ := zoom_test c (inv_pos.mpr hp) hφ
  have h₁ := zoom_integral (f := fun z => ψ z*g z) c hp
    (hψ.1.continuous.stronglyMeasurable.mul hg)
  have hd : Continuous (fun z => fderiv ℝ ψ z t) :=
    (hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have h₂ := zoom_integral (f := fun z => fderiv ℝ ψ z t*f z) c hp
    (hd.stronglyMeasurable.mul hf)
  have he : (∫ z, ψ (zoom c s z)*g (zoom c s z))=
      -(∫ z, fderiv ℝ ψ (zoom c s z) t*f (zoom c s z)) := by
    rw [h₁,h₂,a ψ hψ,smul_neg]
  have hleft (z : Plane) : ψ (zoom c s z)=φ z := congrArg φ (zoom_inverse c hp z)
  have hright (z : Plane) : fderiv ℝ ψ (zoom c s z) t=s⁻¹*fderiv ℝ φ z t :=
    zoom_derivative c hp hφ.1 z t
  simp only [hleft,hright,mul_assoc] at he
  rw [integral_const_mul] at he
  simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul,mul_left_comm (φ _) s]
  rw [integral_const_mul,he,mul_neg,mul_inv_cancel_left₀ hp.ne']

/-- Composition with a dilation multiplies every weak derivative by s. -/
theorem scaleAt_gradient (c : Plane) (hp : 0 < s) (hx : x ∈ wholeFirst.space) :
    WholeGrad (scaleAt c s Plane x) (s • scaleAt c s Tensor (wholeGradient x)) := by
  intro i j
  have hm {ι : Type} [Fintype ι] (z : Whole (EuclideanSpace ℝ ι)) (k : ι) :
      StronglyMeasurable (fun t => z t k) :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_stronglyMeasurable (Lp.stronglyMeasurable z)
  apply (zoom_partial c hp (whole_graph.spec hx i j) (hm x i) (hm _ (i,j))).congr
  · filter_upwards [scaleAt_ae c hp x] with z hz
    rw [hz]
    rfl
  · filter_upwards [Lp.coeFn_smul s (scaleAt c s Tensor (wholeGradient x)),
      scaleAt_ae c hp (wholeGradient x)] with z hz he
    rw [hz,Pi.smul_apply,Pi.smul_apply,he,PiLp.smul_apply]
    rfl

/-- Membership and the exact scaled weak gradient. -/
theorem scaleAt_first (c : Plane) (hp : 0 < s) (hx : x ∈ wholeFirst.space) :
    scaleAt c s Plane x ∈ wholeFirst.space ∧
    wholeGradient (scaleAt c s Plane x)=s • scaleAt c s Tensor (wholeGradient x) := by
  have h := scaleAt_gradient c hp hx
  exact ⟨⟨_,h⟩,whole_graph.eval h⟩

/-- The gradient mass is scale invariant in dimension two. -/
theorem scaleAt_energy (c : Plane) (hp : 0 < s) (hx : x ∈ wholeFirst.space) :
    ‖wholeGradient (scaleAt c s Plane x)‖=‖wholeGradient x‖ := by
  rw [(scaleAt_first c hp hx).2,norm_smul,Real.norm_of_nonneg hp.le,scaleAt_norm c hp,
    mul_inv_cancel_left₀ hp.ne']

end CNSAV.Domain
