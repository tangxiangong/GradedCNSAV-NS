import CNSAV.DepthSweep

/-! Unweighted mass controlled by a weighted mass and weighted gradient on a convex domain. -/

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

/-- Apply two real squares to the radial derivative at a point to
avoid any derivative of the distance function itself. -/
theorem flux_point (B : Radii Ω) (φ : Plane → ℝ) (hx : x ∈ Ω.region) :
    B.a^2*φ x^2+2*B.a*flux B φ x ≤
      18*(depth B x^2*φ x^2)+8*(diam Ω.region)^2*energy B φ x := by
  have hd := dist_le_diam_of_mem Ω.bounded hx (center_mem B)
  rw [dist_eq_norm] at hd
  have hi := (abs_real_inner_le_norm (nabla φ x) (x-B.center)).trans
    (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
  have h := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs] at h
  unfold flux energy
  linarith only [sq_nonneg (B.a*φ x-6*depth B x*φ x),
    sq_nonneg (B.a*φ x-4*depth B x*⟪nabla φ x,x-B.center⟫),
    mul_le_mul_of_nonneg_left h (sq_nonneg (depth B x))]

/-- A weighted Poincaré estimate with a lower-order term. The latter is
removed by centering the scalar on the inner half of the polygon. -/
theorem lower_order (B : Radii Ω) (hf : ContDiff ℝ ∞ φ) :
    B.a^2*(∫ x, φ x^2 ∂area Ω) ≤
      18*(∫ x, depth B x^2*φ x^2 ∂area Ω)+
      8*(diam Ω.region)^2*∫ x, energy B φ x ∂area Ω := by
  have hc := hf.continuous
  have hd := depth_cont B
  have hg := (nabla_smooth hf).continuous
  have hi : Integrable (flux B φ) (area Ω) :=
    area_integrable Ω (by unfold flux; fun_prop)
  have hj := area_integrable Ω (φ := fun x => φ x^2) (hc.pow _)
  have hl := area_integrable Ω (φ := fun x => depth B x^2*φ x^2) ((hd.pow _).mul (hc.pow _))
  have hm := area_integrable Ω (energy_cont B hf)
  have he := integral_mono_ae ((hj.const_mul (B.a^2)).add (hi.const_mul (2*B.a)))
    ((hl.const_mul 18).add (hm.const_mul (8*(diam Ω.region)^2)))
    ((ae_restrict_mem (μ := volume) Ω.isOpen.measurableSet).mono fun _ hx => flux_point B φ hx)
  simp only [Pi.add_apply] at he
  rw [integral_add (hj.const_mul _) (hi.const_mul _),integral_add (hl.const_mul _) (hm.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul] at he
  exact (le_add_of_nonneg_right (mul_nonneg (mul_nonneg zero_le_two B.pos.le)
    (flux_nonneg B hf))).trans he

end Conjugacy

end CNSAV.Domain
