import CNSAV.CriticalExponent

/-! Local alternative between a large difference and comparable values on a ball. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace Critical
variable {r p c d a b S D M : ℝ} {μ : Measure Plane}
    {x y : Plane} {E : Type*} [NormedAddCommGroup E] {f : Plane → E} {n : ℕ}

/-- A nonzero displacement inside a ball can be charged to the jump density.
At zero displacement both sides vanish. -/
theorem distance_charge (hr : 0 < r) (f : Plane → E) (hy : y ∈ ball x d) :
    ‖f x-f y‖^2 ≤ (d^2*(d^2)^r)*differences r f (x,y) := by
  by_cases he : x=y
  · subst y
    simp [differences]
  have hb := mem_ball.mp hy
  rw [dist_comm,dist_eq_norm] at hb
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  have hd := hp.trans hb
  have h : d^2*(d^2)^r=d^(2+2*r) := by
    rw [Real.rpow_add hd,Real.rpow_mul hd.le,Real.rpow_two]
  rw [h]
  change _ ≤ _ * (‖f x-f y‖^2/‖x-y‖^(2+2*r))
  calc
    _ = ‖x-y‖^(2+2*r) * (‖f x-f y‖^2/‖x-y‖^(2+2*r)) := by
        exact (mul_div_cancel₀ _ (by positivity)).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hp.le hb.le (by positivity))
      (by positivity)

/-- Pointwise estimate in the averaging ball for the truncated power. -/
theorem clip_ball (hr : r ∈ Ioo (0:ℝ) 1) (f : Plane → E) (n : ℕ) (hy : y ∈ ball x d) :
    clip f n x ^ power r ≤
      4*d^2*(d^2 * clip f n x ^ power r)^r * differences r f (x,y) +
        2^power r * clip f n y ^ power r := by
  have hx := clip_nonneg f n x
  have hz := clip_nonneg f n y
  have hn : 0 ≤ differences r f (x,y) := by unfold differences; positivity
  have hp : 0 < power r := lt_trans (by norm_num) (two_lt hr)
  by_cases h : clip f n x ≤ 2*clip f n y
  · apply le_add_of_nonneg_of_le (by positivity)
    rw [← Real.mul_rpow (by norm_num) hz]
    exact Real.rpow_le_rpow hx h hp.le
  apply le_add_of_le_of_nonneg _ (by positivity)
  have hg : clip f n x ≤ 2 * ‖f x-f y‖ := by linarith [clip_sub f n x y]
  have hs := pow_le_pow_left₀ hx hg 2
  rw [Real.mul_rpow (sq_nonneg _) (by positivity)]
  calc
    _ = (clip f n x ^ power r)^r * (clip f n x)^2 := split hr hx
    _ ≤ (clip f n x ^ power r)^r * (4*(d^2*(d^2)^r*differences r f (x,y))) :=
      mul_le_mul_of_nonneg_left (by linarith [distance_charge hr.1 f hy]) (by positivity)
    _ = _ := by ring

/-- Integration of the local alternative with the lower area density. -/
theorem ball_estimate (hr : r ∈ Ioo (0:ℝ) 1) (hf : MemLp f 2 μ) (n : ℕ)
    (hd : c*d^2 ≤ μ.real (ball x d) ∧ μ (ball x d) ≠ ⊤)
    (hi : Integrable (fun y => differences r f (x,y)) μ) :
    c*d^2*clip f n x ^ power r ≤
      4*d^2*(d^2 * clip f n x ^ power r)^r * (∫ y, differences r f (x,y) ∂μ) +
        2^power r * ∫ y, clip f n y ^ power r ∂μ := by
  have hx := clip_nonneg f n x
  have hm : Integrable (fun y => 4*d^2*(d^2 * clip f n x ^ power r)^r *
      differences r f (x,y) + 2^power r * clip f n y ^ power r) μ :=
    (hi.const_mul (4*d^2*(d^2 * clip f n x ^ power r)^r)).add
    ((clip_integrable hr hf n).const_mul (2^power r))
  have ht := setIntegral_mono_on (integrableOn_const hd.2) hm.integrableOn measurableSet_ball
    (fun y hy => clip_ball hr f n hy)
  rw [setIntegral_const,smul_eq_mul] at ht
  have hn := setIntegral_le_integral (s := ball x d) hm (Eventually.of_forall fun y => by
    have hy := clip_nonneg f n y
    unfold differences
    positivity)
  rw [integral_add (hi.const_mul _) ((clip_integrable hr hf n).const_mul _),
    integral_const_mul,integral_const_mul] at hn
  exact (mul_le_mul_of_nonneg_right hd.1 (by positivity)).trans (ht.trans hn)

end Critical

end CNSAV.Domain
