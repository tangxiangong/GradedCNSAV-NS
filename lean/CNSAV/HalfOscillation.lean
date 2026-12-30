import CNSAV.SegmentIntegral

/-! Two half-segment estimates averaged independently over the endpoints. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {x y z c : Plane} {φ : Plane → ℝ} {f : Plane → Plane}
    {s t a C : ℝ} {p q : Scalar Ω} {u v : Velocity Ω} {B : Radii Ω}

/-- Squared difference from one endpoint to the midpoint. -/
noncomputable def halfLoss (φ : Plane → ℝ) (y x : Plane) :=
  (φ x-φ (zoom y (1/2) x))^2

/-- Uniform integral bound for all choices of the other endpoint. -/
theorem half_loss_integral (hφ : ContDiff ℝ ∞ φ) (hy : y ∈ Ω.region) :
    (∫ x, halfLoss φ y x ∂area Ω) ≤ (diam Ω.region)^2*
      (2*∫ x, ‖nabla φ x‖^2 ∂area Ω) := by
  have hn : Continuous (nabla φ) :=
    (show ContDiff ℝ ∞ (nabla φ) from (contDiff_piLp _).mpr fun i =>
      (hφ.fderiv_right (by simp)).clm_apply contDiff_const).continuous
  have hf := hn.norm.pow 2
  have he := average_halves hy hf (fun x => sq_nonneg _)
  apply le_trans _ (mul_le_mul_of_nonneg_left he (sq_nonneg _))
  rw [← integral_const_mul]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    ((halves_integrable Ω y hf).integral_prod_left.const_mul _)
  exact (ae_restrict_mem (μ := volume) Ω.isOpen.measurableSet).mono
    (fun _ hx => segment_cost hφ hx hy)

/-- Product integrability on the bounded polygon for both endpoint orderings. -/
theorem half_integrable (Ω : Polygon) (hφ : Continuous φ) :
    Integrable (Function.uncurry (halfLoss φ)) ((area Ω).prod (area Ω)) := by
  have hc : Continuous (Function.uncurry (halfLoss φ)) := by
    unfold Function.uncurry halfLoss zoom
    fun_prop
  rw [area,Measure.prod_restrict]
  exact (hc.continuousOn.integrableOn_compact ((compact_closure Ω).prod (compact_closure Ω)))
    |>.mono_set (prod_mono subset_closure subset_closure)

/-- Split the full oscillation at the common midpoint. -/
theorem sum_halves (x y : Plane) (φ : Plane → ℝ) :
    (φ x-φ y)^2 ≤ 2*halfLoss φ y x+2*halfLoss φ x y := by
  have e : zoom x (1/2) y=zoom y (1/2) x := by unfold zoom; module
  rw [halfLoss,halfLoss,e]
  nlinarith only [sq_nonneg (φ x+φ y-2*φ (zoom y (1/2) x))]

/-- Average squared oscillation over independent endpoints. -/
theorem double_cost (Ω : Polygon) (hφ : ContDiff ℝ ∞ φ) :
    (∫ y, ∫ x, (φ x-φ y)^2 ∂area Ω ∂area Ω) ≤
      8*(area Ω).real univ*(diam Ω.region)^2*(∫ x, ‖nabla φ x‖^2 ∂area Ω) := by
  have hi := half_integrable Ω hφ.continuous
  have hm := integral_mono_ae hi.integral_prod_left (integrable_const
    ((diam Ω.region)^2*(2*∫ x, ‖nabla φ x‖^2 ∂area Ω)))
    ((ae_restrict_mem (μ := volume) Ω.isOpen.measurableSet).mono
      fun _ hy => half_loss_integral hφ hy)
  rw [integral_const,smul_eq_mul] at hm
  have h (y : Plane) :
      (∫ x, (φ x-φ y)^2 ∂area Ω) ≤ 2*(∫ x, halfLoss φ y x ∂area Ω)+
        2*∫ x, halfLoss φ x y ∂area Ω := by
    have h₁ : Continuous (halfLoss φ y) := by
      have := hφ.continuous
      unfold halfLoss zoom
      fun_prop
    have h₂ : Continuous (fun x => halfLoss φ x y) := by
      have := hφ.continuous
      unfold halfLoss zoom
      fun_prop
    rw [← integral_const_mul,← integral_const_mul,← integral_add
      ((area_integrable Ω h₁).const_mul _) ((area_integrable Ω h₂).const_mul _)]
    exact integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
      (((area_integrable Ω h₁).const_mul _).add ((area_integrable Ω h₂).const_mul _))
      (Eventually.of_forall fun x => sum_halves x y φ)
  have hu := integral_mono_of_nonneg (Eventually.of_forall
    fun y => integral_nonneg (fun x => sq_nonneg (φ x-φ y)))
    ((hi.integral_prod_left.const_mul (2:ℝ)).add (hi.integral_prod_right.const_mul (2:ℝ)))
    (Eventually.of_forall h)
  simp only [Pi.add_apply] at hu
  rw [integral_add (hi.integral_prod_left.const_mul _) (hi.integral_prod_right.const_mul _),
    integral_const_mul,integral_const_mul] at hu
  simp only [Function.uncurry_apply_pair] at hm hu
  rw [← integral_integral_swap (f := halfLoss φ) hi] at hu
  linarith only [hu,hm]

end CNSAV.Domain
