import CNSAV.ScalarZoom

/-! Identification of the double integral of the squared oscillation with the variance in the physical mass space. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {x y z c : Plane} {φ : Plane → ℝ} {f : Plane → Plane}
    {s t a C : ℝ} {p q : Scalar Ω} {u v : Velocity Ω} {B : Radii Ω}

/-- Physical mass of an open nonempty polygon is strictly positive. -/
theorem area_positive (Ω : Polygon) : 0 < (area Ω).real univ := by
  rw [Measure.real,area,Measure.restrict_apply_univ]
  exact ENNReal.toReal_pos (Ω.isOpen.measure_pos volume Ω.nonempty).ne'
    Ω.bounded.measure_lt_top.ne

/-- Squared norm as an integral for a specified L² representative. -/
theorem mass_square_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : Mass Ω E} {g : Plane → E} (he : w =ᵐ[area Ω] g) :
    ‖w‖^2=∫ x, ‖g x‖^2 ∂area Ω :=
  (mass_square w).trans (integral_congr_ae (he.mono fun _ h => by simp only [h]))

/-- Scalar variance identity for two independent physical points.
Both normalization factors are retained until the limiting step. -/
theorem mass_variance (he : p =ᵐ[area Ω] φ) :
    (∫ y, ∫ x, (φ x-φ y)^2 ∂area Ω ∂area Ω)=
      2*(area Ω).real univ*‖p‖^2-2*⟪constantOne Ω,p⟫^2 := by
  have hm := (Lp.memLp p).ae_eq he
  have hi := hm.integrable (by norm_num)
  have hj : Integrable (fun x => (φ x)^2) (area Ω) := by
    simpa only [Real.norm_eq_abs,sq_abs] using
      (memLp_two_iff_integrable_sq_norm hm.1).mp hm
  let V := (area Ω).real univ
  let m := ∫ x, φ x ∂area Ω
  have hv : (∫ x, φ x^2 ∂area Ω)=‖p‖^2 := by
    simpa only [Real.norm_eq_abs,sq_abs] using (mass_square_ae he).symm
  have h (y : Plane) :
      (∫ x, (φ x-φ y)^2 ∂area Ω)=‖p‖^2-2*φ y*m+V*φ y^2 := by
    simp_rw [show ∀ x, (φ x-φ y)^2=(φ x)^2-2*φ y*φ x+φ y^2 by intro x; ring]
    have ht : Integrable (fun x => φ x^2-2*φ y*φ x) (area Ω) :=
      hj.sub (hi.const_mul _)
    rw [integral_add ht (integrable_const _),
      integral_sub hj (hi.const_mul _),hv,integral_const_mul,integral_const,smul_eq_mul]
  simp_rw [h]
  have ht : Integrable (fun x => ‖p‖^2-2*φ x*m) (area Ω) :=
    (integrable_const _).sub ((hi.const_mul _).mul_const _)
  rw [integral_add ht
    (hj.const_mul _),integral_sub (integrable_const _) ((hi.const_mul _).mul_const _),
    integral_mul_const,integral_const_mul,integral_const_mul,hv,integral_const,
    smul_eq_mul,integral_one,integral_congr_ae he]
  unfold V m
  ring

end CNSAV.Domain
