import CNSAV.DepthSmoothing
import CNSAV.MassDominated

/-! The regularized depth is a uniformly Lipschitz compact test converging to the geometric weight. -/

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
variable {k : Plane → ℝ}

/-- Smoothing at radius r still leaves a full strip of width r on
which the cutoff vanishes. -/
theorem smooth_test (B : Radii Ω) (hk : Mollifier r k) (hr : 0 < r) :
    Test Ω (smooth B r k) := by
  refine ⟨hk.compact.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    hk.smooth (cut_cont B r).locallyIntegrable,?_⟩
  have hs : Function.support (smooth B r k) ⊆ {x | r ≤ depth B x} := by
    intro x hx
    change r ≤ depth B x
    apply le_of_not_gt
    intro h
    apply hx
    rw [average]
    rw [← integral_zero (α := Plane) (μ := volume) (G := ℝ)]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : k z=0
    · rw [hz,zero_mul]
    have hh := depth_lip B (x-z) x
    rw [dist_comm,dist_eq_norm,sub_sub_cancel] at hh
    rw [cut,max_eq_right (by linarith only [h,hh,hk.radius _ hz]),mul_zero]
  exact (closure_minimal hs (isClosed_le continuous_const (depth_cont B))).trans
    (fun _ hx => inside (hr.trans_le hx))

/-- The scalar derivative and the Cartesian gradient have the same
operator bound, without a dimension-dependent loss. -/
theorem gradient_le (φ : Plane → ℝ) (x : Plane) : ‖nabla φ x‖ ≤ ‖fderiv ℝ φ x‖ := by
  rcases (norm_nonneg (nabla φ x)).eq_or_lt with he|he
  · rw [← he]; exact norm_nonneg _
  have h := (fderiv ℝ φ x).le_opNorm (nabla φ x)
  rw [directional_inner,real_inner_self_eq_norm_sq,Real.norm_of_nonneg (sq_nonneg _),sq] at h
  exact le_of_mul_le_mul_right h he

/-- Unit mass averaging preserves the unit gradient bound even as
the smoothing scale tends to zero. -/
theorem smooth_gradient (B : Radii Ω) (hk : Mollifier r k) (x : Plane) :
    ‖nabla (smooth B r k) x‖ ≤ 1 := by
  have hl : LipschitzWith 1 (smooth B r k) := LipschitzWith.of_le_add fun x y => by
    simpa only [NNReal.coe_one,one_mul] using
      (sub_le_iff_le_add'.mp (smooth_difference B hk x y))
  exact (gradient_le _ _).trans (norm_fderiv_le_of_lipschitz ℝ hl)

/-- Smooth compact interior cutoffs on a single fixed scale sequence. -/
noncomputable def cutoff (B : Radii Ω) (n : ℕ) :=
  smooth B (radiusSeq n) (scaledDensity (radiusSeq n))

/-- Pointwise convergence of the smooth compact cutoffs. -/
theorem cutoff_limit (B : Radii Ω) (x : Plane) :
    Tendsto (fun n => cutoff B n x) atTop (𝓝 (depth B x)) := by
  have hl : Tendsto (fun n => depth B x-3*radiusSeq n) atTop (𝓝 (depth B x)) := by
    simpa using (tendsto_const_nhds (x := depth B x)).sub
      ((tendsto_const_nhds (x := (3:ℝ))).mul (radiusSeq_limit.mono_right nhdsWithin_le_nhds))
  have he (n : ℕ) := bounds B (scaled_density (radiusSeq_pos n)) (radiusSeq_pos n) x
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (fun n => (le_max_left _ _).trans (he n).1) (fun n => (he n).2)

end Conjugacy

end CNSAV.Domain
