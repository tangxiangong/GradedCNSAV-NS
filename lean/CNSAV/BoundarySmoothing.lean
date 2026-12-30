import CNSAV.InteriorZoom

/-! Uniform approximation of continuous representatives up to the actual polygonal boundary. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X Y : Whole E} {p : Plane → E} {s r : ℕ → ℝ} {c x : Plane}
variable {T : Triangle} {f : Plane → E} {δ k : Plane → ℝ}
    {K O : Set Plane} {R a b : ℝ} {u z : Plane} {v : E} {F : Whole E} {D : Whole ℝ}
variable [CompleteSpace E]

/-- Local oscillation controls a smoothed value independently of the
chosen L² representative outside the open set. -/
theorem Mollifier.near (m : Mollifier R k) (ho : IsOpen O)
    (he : F =ᵐ[volume.restrict O] f) (hx : x ∈ buffered O R)
    (hd : ∀ y ∈ O, ‖x-y‖ ≤ R → ‖f y-v‖ ≤ a) :
    ‖convolve k F x-v‖ ≤ a := by
  have ht := m.toKernel.reflection x
  have hi := ht.1.continuous.integrable_of_hasCompactSupport ht.2.1 (μ := volume)
  have hu : (∫ y, k (x-y))=1 := (integral_sub_left_eq_self k volume x).trans m.unit
  have hv : (∫ y, k (x-y) • v)=v := by rw [integral_smul_const,hu,one_smul]
  rw [convolve_swap,← hv,← integral_sub (m.toKernel.integrable_swap F x) (hi.smul_const v)]
  apply (norm_integral_le_of_norm_le (hi.mul_const a) ?_).trans_eq
  · rw [integral_mul_const,hu,one_mul]
  filter_upwards [(ae_restrict_iff' ho.measurableSet).mp he] with y hy
  by_cases hz : k (x-y)=0
  · simp [hz]
  have hr := m.radius _ hz
  have hm : y ∈ O := by simpa using hx (x-y) hr
  rw [hy hm,← smul_sub,norm_smul,Real.norm_of_nonneg (m.positive _)]
  exact mul_le_mul_of_nonneg_left (hd y hm hr) (m.positive _)

/-- The amount of motion is exactly the contraction loss times the
distance to the center. -/
theorem InteriorZoom.displacement (n : ℕ) (c x : Plane) :
    dist x (zoom c (factor n) x)=amount n*dist x c := by
  have he : x-zoom c (factor n) x=amount n • (x-c) := by unfold zoom factor; module
  have ha : 0 < amount n := radiusSeq_pos _
  rw [dist_eq_norm,he,norm_smul,Real.norm_of_nonneg ha.le,dist_eq_norm]

/-- Uniformity uses a single modulus on the closed set. No value of F
on the boundary is used in the approximation. -/
theorem InteriorZoom.uniform (hk : Convex ℝ K) (hc : IsCompact K) (hR : 0 < R)
    (hi : ball c (2*R) ⊆ interior K) (hf : ContinuousOn f K)
    (he : F =ᵐ[volume.restrict (interior K)] f) (ha : 0 < a) :
    ∀ᶠ n in atTop, ∀ x ∈ K, ‖smooth c R n F x-f x‖ ≤ a := by
  obtain ⟨d,hd,h⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous hf) a ha
  obtain ⟨L,hL⟩ := hc.isBounded.subset_closedBall c
  have ht : Tendsto (fun n => radius R n + amount n*L) atTop (𝓝 0) := by
    simpa using (tendsto_nhds_of_tendsto_nhdsWithin (radius_limit hR)).add
      (amount_limit.mul_const L)
  filter_upwards [ht.eventually (gt_mem_nhds hd)] with n hn
  intro x hx
  apply (scaled_density (radius_pos hR n)).near isOpen_interior he (margin hk hR hi n hx)
  intro y hy hyx
  rw [← dist_eq_norm]
  apply (h y (interior_subset hy) x hx _).le
  apply (dist_triangle y (zoom c (factor n) x) x).trans_lt
  rw [dist_comm y,dist_comm _ x,displacement]
  exact (add_le_add (by rwa [dist_eq_norm])
    (mul_le_mul_of_nonneg_left (mem_closedBall.mp (hL hx)) (radiusSeq_pos _).le)).trans_lt hn

end CNSAV.Domain
