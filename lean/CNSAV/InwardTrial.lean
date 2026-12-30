import CNSAV.PolygonProfile
import CNSAV.KernelDifference
import CNSAV.SpreadGradient
import CNSAV.ScaledGradient

/-! A localized convolution sampled at interior points of the polygon. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace Upper
variable {r s d M C : ℝ} {p t : Plane} {k : Plane → ℝ} {x y : Whole Plane}
variable {B : Radii Ω} {u v : Velocity Ω} {z w : Plane} {j : Fin 2}

/-- Dilate about the interior center, then restrict the convolution
to the original polygon. This uses zero extension only in L². -/
noncomputable def trial (B : Radii Ω) (s : ℝ) (a : Kernel k) (u : Velocity Ω) :=
  localize Ω Plane (scaleAt B.center (1-s) Plane (a.mass (spread Ω Plane u)))

/-- Pointwise representative of the localized trial. -/
theorem trial_ae (B : Radii Ω) (hs : s < 1) (a : Kernel k) (u : Velocity Ω) :
    trial B s a u =ᵐ[area Ω] fun z => convolve k (spread Ω Plane u) (B.shrink s z) := by
  have hp := sub_pos.mpr hs
  have h := (scaleAt_ae B.center hp (a.mass (spread Ω Plane u))).trans
    ((zoom_quasi B.center hp).ae_eq (a.mass_ae (spread Ω Plane u)))
  refine (localize_ae Ω _).trans (EventuallyEq.trans (ae_restrict_of_ae h) ?_)
  filter_upwards with z
  rw [Function.comp_apply,show zoom B.center (1-s) z=B.shrink s z by
    unfold zoom Radii.shrink; module]

/-- L² bound from the exact dilation Jacobian and the probability normalization. -/
theorem trial_mass (B : Radii Ω) (hs : s ∈ Ioo (0:ℝ) (1/2))
    (a : Mollifier M k) (u : Velocity Ω) :
    ‖trial B s a.toKernel u‖ ≤ 2*‖u‖ := by
  have hp : 0 < 1-s := by linarith [hs.2]
  apply (localize_le Ω _).trans
  rw [scaleAt_norm _ hp]
  exact mul_le_mul ((inv_le_iff_one_le_mul₀ hp).mpr (by linarith [hs.2]))
    ((a.contraction _).trans_eq (LinearIsometry.norm_map _ _)) (norm_nonneg _) (by norm_num)

/-- A length fixed by the two radii determines both scales. -/
noncomputable def length (B : Radii Ω) := 3+B.a+B.b

/-- Strict positivity of the rescaling length. -/
theorem length_pos (B : Radii Ω) : 0 < length B := by
  unfold length
  linarith [B.outer,B.pos]

/-- The contraction lies in the admissible interval at every small scale. -/
theorem amount (B : Radii Ω) (hd : d ∈ Ioc (0:ℝ) 1) :
    d/length B ∈ Ioo (0:ℝ) (1/2) := by
  refine ⟨div_pos hd.1 (length_pos _),(div_lt_iff₀ (length_pos _)).mpr ?_⟩
  unfold length
  linarith [B.pos,B.outer,hd.2]

/-- The averaging disk lies in the polygon and reaches only points
within distance `d` of the original center. -/
theorem inside (B : Radii Ω) (hd : d ∈ Ioc (0:ℝ) 1) (hz : z ∈ Ω.region)
    (hw : ‖B.shrink (d/length B) z-w‖ ≤ B.a*(d/length B)) :
    w ∈ closedBall z d ∩ Ω.region := by
  have hs := amount B hd
  have he : dist (B.shrink (d/length B) z) z ≤ B.b*(d/length B) := by
    rw [dist_eq_norm,show B.shrink (d/length B) z-z=(d/length B) • (B.center-z) by
      unfold Radii.shrink; module,norm_smul,Real.norm_of_nonneg hs.1.le,← dist_eq_norm,
      dist_comm,mul_comm B.b]
    exact mul_le_mul_of_nonneg_left (mem_ball.mp (B.outside hz)).le hs.1.le
  rw [norm_sub_rev] at hw
  refine ⟨mem_closedBall.mpr ?_,?_⟩
  · rw [← dist_eq_norm] at hw
    apply (dist_triangle w (B.shrink (d/length B) z) z).trans
    apply (add_le_add hw he).trans
    rw [← add_mul,← mul_div_assoc,div_le_iff₀ (length_pos _)]
    unfold length
    nlinarith [hd.1]
  · simpa only [add_sub_cancel] using B.support hs (subset_closure hz) hw

end Upper

end CNSAV.Domain
