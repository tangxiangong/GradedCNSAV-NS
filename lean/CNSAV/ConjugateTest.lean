import CNSAV.SmoothConjugates
import CNSAV.DepthTests

/-! A Caccioppoli inequality obtained by testing the harmonic equation with the cutoff squared times the conjugate. -/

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
variable {θ : Plane → ℝ}

/-- Product rule for the compactly supported harmonic test. -/
theorem cutoff_product (ht : ContDiff ℝ ∞ θ) (hf : ContDiff ℝ ∞ ψ) (x : Plane) :
    nabla (fun z => θ z*θ z*ψ z) x=θ x^2 • nabla ψ x+(2*θ x*ψ x) • nabla θ x := by
  have h := (ht.differentiable (by simp) x).hasFDerivAt
  have k := (hf.differentiable (by simp) x).hasFDerivAt
  change nabla (θ*θ*ψ) x=_
  ext j
  simp only [nabla_apply,Pi.mul_apply,((h.mul h).mul k).fderiv,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  ring

/-- A scalar square gives the pointwise absorption of the derivative
falling on the cutoff. -/
theorem absorb (s t a b : ℝ) (he : |b| ≤ a) :
    s^2*a^2 ≤ 2*(s^2*a^2+2*s*t*b)+4*t^2 := by
  have hi := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hi
  linarith only [sq_nonneg (s*b+2*t),mul_le_mul_of_nonneg_left hi (sq_nonneg s)]

/-- Pointwise inequality with a full harmonic test term. -/
theorem SmoothPair.cross (hp : SmoothPair Ω φ ψ) (ht : Test Ω θ)
    (hb : ‖nabla θ x‖ ≤ 1) (hx : x ∈ Ω.region) :
    θ x^2*‖nabla φ x‖^2 ≤ 2*⟪nabla (fun z => θ z*θ z*ψ z) x,nabla ψ x⟫+4*ψ x^2 := by
  rw [hp.lengths hx,cutoff_product ht.smooth hp.right,inner_add_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,real_inner_smul_left]
  exact absorb _ _ _ _ ((abs_real_inner_le_norm _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) hb))

/-- The gradient energy of the first scalar, weighted by any compact
unit-Lipschitz test, is bounded solely by the mass of its conjugate. -/
theorem SmoothPair.cutoff_energy (hp : SmoothPair Ω φ ψ) (ht : Test Ω θ)
    (hb : ∀ x, ‖nabla θ x‖ ≤ 1) :
    (∫ x, θ x^2*‖nabla φ x‖^2 ∂area Ω) ≤ 4*∫ x, ψ x^2 ∂area Ω := by
  let f := fun z => θ z*θ z*ψ z
  have he : Test Ω f := ht.transfer ((ht.smooth.mul ht.smooth).mul hp.right) (by
    intro z hz; simp [f,hz])
  have hi := area_integrable Ω (φ := fun x => θ x^2*‖nabla φ x‖^2)
    ((ht.smooth.continuous.pow _).mul ((nabla_smooth hp.left).continuous.norm.pow _))
  have hj := area_integrable Ω (φ := fun x => ⟪nabla f x,nabla ψ x⟫)
    ((nabla_smooth he.smooth).continuous.inner (nabla_smooth hp.right).continuous)
  have hk := area_integrable Ω (φ := fun x => ψ x^2) (hp.right.continuous.pow _)
  have hh := integral_mono_ae hi ((hj.const_mul 2).add (hk.const_mul 4))
    ((ae_restrict_mem (μ := volume) Ω.isOpen.measurableSet).mono fun _ hx =>
      hp.cross ht (hb _) hx)
  simp only [Pi.add_apply] at hh
  rwa [integral_add (hj.const_mul _) (hk.const_mul _),integral_const_mul,integral_const_mul,
    hp.harmonic he,mul_zero,zero_add] at hh

end Conjugacy

end CNSAV.Domain
