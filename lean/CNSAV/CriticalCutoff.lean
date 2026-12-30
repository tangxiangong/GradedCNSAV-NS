import CNSAV.CriticalBall
import CNSAV.CriticalMass
import CNSAV.BallDensity

/-! Integration at the critical power with constants independent of the truncation height. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace Critical
variable {r p c d a b S D M : ℝ} {μ : Measure Plane}
    {x y : Plane} {E : Type*} [NormedAddCommGroup E] {f : Plane → E} {n : ℕ}
variable [NormedSpace ℝ E] [SFinite μ] {v : Lp E 2 μ}

/-- The intrinsic double integral is finite on the fractional space. -/
theorem integrable (hv : v ∈ (fractionalClass E μ r).space) :
    Integrable (differences r v) (μ.prod μ) :=
  (mass_integrable (fractional_mem.mp hv)).congr (Eventually.of_forall (jump_sq _ _))

/-- Integrate the bound at the optimized radius and divide by the
fractional power of the clipped mass, with a separate zero case. -/
theorem uniform_cutoff (hr : r ∈ Ioo (0:ℝ) 1) (hd : Density μ c)
    (hv : v ∈ (fractionalClass E μ r).space) (n : ℕ) :
    (∫ x, clip v n x ^ power r ∂μ) ≤ (cost r c*(fractionalClass E μ r).size v)^power r := by
  let S := ∫ x, clip v n x ^ power r ∂μ
  have hs : 0 ≤ S := integral_nonneg fun x => Real.rpow_nonneg (clip_nonneg _ _ _) _
  have hi := integrable hv
  have hm := mass_integrable (Lp.memLp v)
  refine close (a := ‖v‖) (b := ‖(jump_graph E μ r).map v‖) hr hd.1 hs
    (norm_nonneg _) (norm_nonneg _) ?_
  intro hp
  let K := (scale r c*S)^r
  have hk : 0 ≤ K := Real.rpow_nonneg (mul_nonneg (scale_pos r hd.1).le hs) _
  have hg : Integrable (fun x => K*(‖v x‖^2+8/c*(∫ y, differences r v (x,y) ∂μ))) μ :=
    (hm.add (hi.integral_prod_left.const_mul (8/c))).const_mul K
  have hu : S ≤ ∫ x, K*(‖v x‖^2+8/c*(∫ y, differences r v (x,y) ∂μ)) ∂μ := by
    refine integral_mono_ae (clip_integrable hr (Lp.memLp v) n) hg ?_
    filter_upwards [hd.2,hi.prod_right_ae] with x hx hix
    apply (optimize hr hd.1 hp (clip_nonneg v n x)
      (D := ∫ y, differences r v (x,y) ∂μ)
      (integral_nonneg fun _ => by unfold differences; positivity)
      (fun d hd' => ball_estimate hr (Lp.memLp v) n (hx d hd') hix)).trans
    exact mul_le_mul_of_nonneg_left (add_le_add
      (pow_le_pow_left₀ (clip_nonneg v n x) (min_le_left _ _) 2) le_rfl) hk
  rw [integral_const_mul,integral_add hm (hi.integral_prod_left.const_mul _),
    integral_const_mul,← integral_prod _ hi,← jump_integral hv,
    ← l2_square (Lp.memLp v),Lp.toLp_coeFn] at hu
  exact hu

end Critical

end CNSAV.Domain
