import CNSAV.DepthDerivative

/-! Transport of a linear lower bound for the boundary weight under centered homotheties; the nonsmooth distance is never differentiated. -/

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

/-- Radial trial density including the exact planar Jacobian. -/
noncomputable def sweep (B : Radii Ω) (φ : Plane → ℝ) (t : ℝ) (x : Plane) :=
  t^2*(t*depth B x+(1-t)*B.a)*φ (zoom B.center t x)^2

/-- Pointwise parameter derivative. -/
noncomputable def rate (B : Radii Ω) (φ : Plane → ℝ) (t : ℝ) (x : Plane) :=
  (2*t*(t*depth B x+(1-t)*B.a)+t^2*(depth B x-B.a))*φ (zoom B.center t x)^2+
  t^2*(t*depth B x+(1-t)*B.a)*(2*φ (zoom B.center t x)*
    fderiv ℝ φ (zoom B.center t x) (x-B.center))

/-- At the original scale the derivative consists of a zeroth-order
term and one weighted directional derivative. -/
noncomputable def flux (B : Radii Ω) (φ : Plane → ℝ) (x : Plane) :=
  (3*depth B x-B.a)*φ x^2+2*depth B x*φ x*⟪nabla φ x,x-B.center⟫

/-- Differentiation of the trial density requires only the derivative of the smooth field. -/
theorem sweep_derivative (B : Radii Ω) (hf : ContDiff ℝ ∞ φ) (t : ℝ) (x : Plane) :
    HasDerivAt (fun s => sweep B φ s x) (rate B φ t x) t := by
  have hz : HasDerivAt (fun s => zoom B.center s x) (x-B.center) t := by
    simpa [zoom] using ((hasDerivAt_id' t).smul_const (x-B.center)).const_add B.center
  have hl := (hasDerivAt_id' t).mul_const (depth B x)
  have hr := ((hasDerivAt_id' t).const_sub 1).mul_const B.a
  have hφ := (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hz
  convert (((hasDerivAt_id' t).pow 2).mul (hl.add hr)).mul (hφ.pow 2) using 1
  simp only [rate,Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Function.comp_apply]
  norm_num only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

/-- The total trial mass at every positive contraction is at most
its value at the identity. -/
theorem sweep_max (B : Radii Ω) (hf : Continuous φ) (ht : t ∈ Ioc (0:ℝ) 1) :
    (∫ x, sweep B φ t x ∂area Ω) ≤ ∫ x, sweep B φ 1 x ∂area Ω := by
  let g := fun z => depth B z*φ z^2
  have hg : Continuous g := (depth_cont B).mul (hf.pow _)
  have h₁ : (fun x => sweep B φ 1 x)=g := by
    funext x
    simp [sweep,g,zoom]
  rw [h₁]
  have hc := depth_cont B
  have hi := area_integrable Ω (φ := sweep B φ t) (by unfold sweep zoom; fun_prop)
  have hj := area_integrable Ω (φ := fun x => g (zoom B.center t x)) (by unfold zoom; fun_prop)
  have hm : ∀ᵐ x ∂area Ω, sweep B φ t x ≤ t^2*g (zoom B.center t x) := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    rw [sweep,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (radial B hx ht) (sq_nonneg _)) (sq_nonneg _)
  apply (integral_mono_ae hi (hj.const_mul _) hm).trans
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (zoom_jacobian (subset_closure (center_mem B)) ht hg
    (fun z => mul_nonneg (depth_nonneg B z) (sq_nonneg _))) (sq_nonneg _)).trans_eq ?_
  rw [← mul_assoc,← mul_pow,mul_inv_cancel₀ ht.1.ne',one_pow,one_mul]

/-- A first-order domain estimate with no boundary integrals. -/
theorem flux_nonneg (B : Radii Ω) (hf : ContDiff ℝ ∞ φ) :
    0 ≤ ∫ x, flux B φ x ∂area Ω := by
  have hd := depth_cont B
  have hc := hf.continuous
  have hj := hf.continuous_fderiv (by simp)
  have h₁ : Continuous (Function.uncurry (rate B φ)) := by
    unfold Function.uncurry rate zoom
    fun_prop
  have he : rate B φ 1=flux B φ := by
    funext x
    simp [rate,flux,zoom,directional_inner]
    ring
  rw [← he]
  exact left_maximum (variation_derivative Ω
    (fun t => show Continuous (sweep B φ t) by unfold sweep zoom; fun_prop) h₁
    (sweep_derivative B hf)) (fun _ => sweep_max B hc)

end Conjugacy

end CNSAV.Domain
