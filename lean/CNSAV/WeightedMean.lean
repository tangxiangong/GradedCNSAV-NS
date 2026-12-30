import CNSAV.CoreMean
import CNSAV.WeightedIncrement
import CNSAV.DepthLoss

/-! A weighted Poincaré estimate on the original open polygon, with a coefficient fixed by the inner radius and diameter. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {x y z c : Plane} {φ : Plane → ℝ} {f : Plane → Plane}
    {s t a C : ℝ} {p q : Scalar Ω} {u v : Velocity Ω} {B : Radii Ω}
variable {w z₀ : Scalar Ω} {i j : Fin 2} {ψ : Plane → ℝ}
    {R M D L K t₀ b d r : ℝ} {X Y : Whole ℝ} {S : Set Plane}
namespace Conjugacy

/-- The inner mean controls the full weighted mass by splitting at the
midpoint of each ray. -/
theorem weighted_mean (B : Radii Ω) (hf : ContDiff ℝ ∞ φ) :
    ∃ m : ℝ, (∫ x, depth B x^2*(φ x-m)^2 ∂area Ω) ≤
      48*(diam Ω.region)^2*∫ x, energy B φ x ∂area Ω := by
  obtain ⟨m,hm⟩ := core_mean B hf
  let f := φ ∘ zoom B.center (1/2)
  have hc : Continuous f := hf.continuous.comp (zoom_smooth _ _).continuous
  have hi := area_integrable Ω (φ := fun x => depth B x^2*(φ x-f x)^2)
    (((depth_cont B).pow _).mul ((hf.continuous.sub hc).pow _))
  have hj := area_integrable Ω (φ := fun x => (f x-m)^2) ((hc.sub continuous_const).pow _)
  have hp (x) : depth B x^2*(φ x-m)^2 ≤
      2*(depth B x^2*(φ x-f x)^2)+(2*B.a^2)*(f x-m)^2 := by
    have hh := pow_le_pow_left₀ (depth_nonneg B x) (depth_le B x) 2
    linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (f x-m)),
      sq_nonneg (depth B x*(φ x-2*f x+m))]
  have hl := integral_mono_of_nonneg
    (Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    ((hi.const_mul 2).add (hj.const_mul (2*B.a^2))) (Eventually.of_forall hp)
  simp only [Pi.add_apply] at hl
  rw [integral_add (hi.const_mul _) (hj.const_mul _),integral_const_mul,integral_const_mul] at hl
  refine ⟨m,hl.trans ?_⟩
  unfold f
  simp only [Function.comp_apply]
  linarith only [hm,increment_total B hf]

/-- Subtracting a constant leaves the energy density unchanged. -/
theorem shift_energy (B : Radii Ω) (hf : ContDiff ℝ ∞ φ) (m : ℝ) :
    energy B (fun x => φ x-m)=energy B φ := by
  funext x
  have he : nabla (fun z => φ z-m) x=nabla φ x := by
    ext j
    rw [nabla_apply,((hf.differentiable (by simp) x).hasFDerivAt.sub_const m).fderiv,nabla_apply]
  rw [energy,energy,he]

/-- Improved Poincaré inequality with one factor of the distance in
the gradient norm. It applies to any smooth scalar on the plane. -/
theorem weighted_poincare (B : Radii Ω) (hf : ContDiff ℝ ∞ φ) :
    ∃ m : ℝ, B.a^2*(∫ x, (φ x-m)^2 ∂area Ω) ≤
      872*(diam Ω.region)^2*∫ x, energy B φ x ∂area Ω := by
  obtain ⟨m,hm⟩ := weighted_mean B hf
  have ht := lower_order B (φ := fun x => φ x-m) (hf.sub contDiff_const)
  rw [shift_energy B hf m] at ht
  exact ⟨m,by linarith only [ht,hm]⟩

end Conjugacy

end CNSAV.Domain
