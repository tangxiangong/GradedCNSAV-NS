import CNSAV.DepthDerivative

/-! The displacement from the inner half of a radial segment is controlled by the squared boundary distance times the squared gradient. -/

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

/-- Along the outer half of a radius every intermediate point retains
at least half the depth of the endpoint. -/
theorem half_depth (B : Radii Ω) (hx : x ∈ Ω.region) (ht : t ∈ Ioc (1/2:ℝ) 1) :
    depth B x ≤ 2*depth B (zoom B.center t x) := by
  have he := radial B hx (show t ∈ Ioc (0:ℝ) 1 from ⟨lt_trans (by norm_num) ht.1,ht.2⟩)
  linarith only [he,mul_nonneg (sub_nonneg.mpr ht.2) B.pos.le,
    mul_le_mul_of_nonneg_right ht.1.le (depth_nonneg B x)]

/-- Pointwise endpoint displacement in the depth weight. -/
theorem increment (B : Radii Ω) (hf : ContDiff ℝ ∞ φ) (hx : x ∈ Ω.region) :
    depth B x^2*(φ x-φ (zoom B.center (1/2) x))^2 ≤
      4*(diam Ω.region)^2*∫ t in Ioc (1/2:ℝ) 1, energy B φ (zoom B.center t x) := by
  have hz : Continuous (fun t => zoom B.center t x) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hi := ((((nabla_smooth hf).continuous.comp hz).norm.pow 2).continuousOn.integrableOn_compact (μ := volume)
    (isCompact_Icc (a := (1/2:ℝ)) (b := 1))).mono_set Ioc_subset_Icc_self
  have hj := (((energy_cont B hf).comp hz).continuousOn.integrableOn_compact (μ := volume)
    (isCompact_Icc (a := (1/2:ℝ)) (b := 1))).mono_set Ioc_subset_Icc_self
  have hm : ∀ᵐ t ∂volume.restrict (Ioc (1/2:ℝ) 1),
      depth B x^2*‖nabla φ (zoom B.center t x)‖^2 ≤ 4*energy B φ (zoom B.center t x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [energy,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (depth_nonneg B x) (half_depth B hx ht) 2).trans_eq (by ring))
      (sq_nonneg _)
  have hh := integral_mono_ae (hi.const_mul _) (hj.const_mul _) hm
  rw [integral_const_mul,integral_const_mul] at hh
  apply (mul_le_mul_of_nonneg_left (segment_cost hf hx (center_mem B)) (sq_nonneg _)).trans
  rw [mul_left_comm,mul_comm (4:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)

/-- Cost of all half-radius displacements without negative powers of the depth. -/
theorem increment_total (B : Radii Ω) (hf : ContDiff ℝ ∞ φ) :
    (∫ x, depth B x^2*(φ x-φ (zoom B.center (1/2) x))^2 ∂area Ω) ≤
      8*(diam Ω.region)^2*∫ x, energy B φ x ∂area Ω := by
  have he := (halves_integrable Ω B.center (energy_cont B hf)).integral_prod_left
  have h := integral_mono_of_nonneg
    (Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (he.const_mul (4*(diam Ω.region)^2))
    ((ae_restrict_mem (μ := volume) Ω.isOpen.measurableSet).mono fun _ hx => increment B hf hx)
  rw [integral_const_mul] at h
  exact (h.trans (mul_le_mul_of_nonneg_left
    (average_halves (center_mem B) (energy_cont B hf) (energy_nonneg B φ))
    (by positivity))).trans_eq (by ring)

end Conjugacy

end CNSAV.Domain
