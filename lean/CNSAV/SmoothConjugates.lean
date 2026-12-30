import CNSAV.DepthDerivative
import CNSAV.StreamTrace

/-! The smooth Cauchy–Riemann system on the polygon and the compact-test harmonicity of its imaginary part. -/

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

/-- Smooth conjugate scalars on the physical domain, with no boundary condition. -/
structure SmoothPair (Ω : Polygon) (φ ψ : Plane → ℝ) : Prop where
  /-- Smooth ambient representative of the first scalar. -/
  left : ContDiff ℝ ∞ φ
  /-- Smooth ambient representative of the conjugate. -/
  right : ContDiff ℝ ∞ ψ
  /-- First Cauchy–Riemann equation. -/
  first : ∀ x ∈ Ω.region, nabla φ x 0=nabla ψ x 1
  /-- Second Cauchy–Riemann equation. -/
  second : ∀ x ∈ Ω.region, nabla φ x 1= -nabla ψ x 0

/-- The two smooth scalars have equal gradient lengths on the open polygon. -/
theorem SmoothPair.lengths (hp : SmoothPair Ω φ ψ) (hx : x ∈ Ω.region) :
    ‖nabla φ x‖^2=‖nabla ψ x‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,
    Fin.sum_univ_two,hp.first x hx,hp.second x hx,norm_neg,add_comm]

/-- Compactly supported tests allow integration by parts with a smooth
field which need not vanish at the boundary. -/
theorem mixed_parts (hf : ContDiff ℝ ∞ φ) (ht : Test Ω θ) (i j : Fin 2) :
    (∫ x, nabla θ x i*nabla φ x j ∂area Ω)=
      -(∫ x, θ x*fderiv ℝ (fun y => fderiv ℝ φ y (axis j)) x (axis i)) := by
  have hs : ContDiff ℝ ∞ (fun y => fderiv ℝ φ y (axis j)) :=
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  rw [classical_partial hs (axis i) θ ht.scalar,neg_neg]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
  rw [nabla_apply,image_eq_zero_of_notMem_tsupport
    (f := fun y => fderiv ℝ θ y (axis i)) (fun h => hx ((ht.along _).inside h)),zero_mul]

/-- Schwarz symmetry cancels the mixed derivatives against every
compactly supported scalar test. -/
theorem SmoothPair.harmonic (hp : SmoothPair Ω φ ψ) (ht : Test Ω θ) :
    (∫ x, ⟪nabla θ x,nabla ψ x⟫ ∂area Ω)=0 := by
  have hc (i j : Fin 2) : Integrable (fun x => nabla θ x i*nabla φ x j) (area Ω) :=
    area_integrable Ω ((((EuclideanSpace.proj i).continuous).comp
      (nabla_smooth ht.smooth).continuous).mul (((EuclideanSpace.proj j).continuous).comp
      (nabla_smooth hp.left).continuous))
  have e : (fun x => ⟪nabla θ x,nabla ψ x⟫) =ᵐ[area Ω]
      (fun x => nabla θ x 1*nabla φ x 0-nabla θ x 0*nabla φ x 1) := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    rw [hp.first x hx,hp.second x hx]
    simp only [PiLp.inner_apply,Fin.sum_univ_two,RCLike.inner_apply,conj_trivial]
    ring
  rw [integral_congr_ae e,integral_sub (hc _ _) (hc _ _),mixed_parts hp.left ht,
    mixed_parts hp.left ht,sub_eq_zero]
  apply congrArg Neg.neg
  exact integral_congr_ae (Eventually.of_forall fun x =>
    congrArg (θ x * ·) (mixed_symmetric hp.left x _ _))

end Conjugacy

end CNSAV.Domain
