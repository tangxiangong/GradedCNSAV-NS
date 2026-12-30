import CNSAV.InteriorKernel
import CNSAV.ScaledMass

/-! A fixed sequence of smooth interior approximations on any convex cell with nonempty interior. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X Y : Whole E} {p : Plane → E} {s r : ℕ → ℝ} {c x : Plane}
variable {T : Triangle} {f : Plane → Plane} {δ k : Plane → ℝ}
    {K O : Set Plane} {R a b : ℝ} {u v z : Plane} {F : Whole Plane} {D : Whole ℝ}

namespace InteriorZoom

/-- Amount of contraction at index n. -/
noncomputable def amount (n : ℕ) := radiusSeq (n+1)

/-- Linear factor of the affine contraction. -/
noncomputable def factor (n : ℕ) := 1-amount n

/-- Physical smoothing radius at that contraction. -/
noncomputable def radius (R : ℝ) (n : ℕ) := R*amount n

/-- All contraction factors are at least one half. -/
theorem lower (n : ℕ) : 1/2 ≤ factor n := by
  unfold factor amount radiusSeq
  have h : (2:ℝ) ≤ ((n+1 : ℕ):ℝ)+1 := by push_cast; linarith only [Nat.cast_nonneg (α := ℝ) n]
  linarith only [one_div_le_one_div_of_le (by norm_num) h]

/-- Contraction is invertible for all n. -/
theorem positive (n : ℕ) : 0 < factor n := lt_of_lt_of_le (by norm_num) (lower n)

/-- Amount tends to zero. -/
theorem amount_limit : Tendsto amount atTop (𝓝 0) :=
  (tendsto_nhds_of_tendsto_nhdsWithin radiusSeq_limit).comp (tendsto_add_atTop_nat 1)

/-- Factors tend to one. -/
theorem factor_limit : Tendsto factor atTop (𝓝 1) := by
  simpa [factor] using amount_limit.const_sub 1

/-- Positive physical radii. -/
theorem radius_pos (hR : 0 < R) (n : ℕ) : 0 < radius R n := mul_pos hR (radiusSeq_pos _)

/-- The radii tend to zero from above. -/
theorem radius_limit (hR : 0 < R) : Tendsto (radius R) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨by simpa [radius] using amount_limit.const_mul R,
    Eventually.of_forall (radius_pos hR)⟩

/-- A fixed inner ball suffices to keep every kernel inside the
open set even at the image of a boundary point. -/
theorem margin (hk : Convex ℝ K) (hR : 0 < R)
    (hi : ball c (2*R) ⊆ interior K) (n : ℕ) (hx : x ∈ K) :
    zoom c (factor n) x ∈ buffered (interior K) (radius R n) := by
  intro z hz
  have ha : 0 < amount n := radiusSeq_pos _
  have h : c-(amount n)⁻¹ • z ∈ interior K := by
    apply hi
    rw [mem_ball,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,
      Real.norm_of_nonneg (by positivity)]
    apply (mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr ha.le)).trans_lt
    rw [radius,mul_left_comm,inv_mul_cancel₀ ha.ne',mul_one]
    linarith only [hR]
  have hh := hk.combo_closure_interior_mem_interior (subset_closure hx) h
    (positive n).le ha (sub_add_cancel 1 (amount n))
  rw [smul_sub,smul_inv_smul₀ ha.ne'] at hh
  convert hh using 1
  rw [zoom,factor]
  module

/-- Classical representative of the contracted smoothing. -/
noncomputable def smooth (c : Plane) (R : ℝ) (n : ℕ) (X : Whole E) :=
  convolve (scaledDensity (radius R n)) X ∘ zoom c (factor n)

/-- Smoothness on the whole ambient plane. -/
theorem regular (c : Plane) (hR : 0 < R) (n : ℕ) (X : Whole E) :
    ContDiff ℝ ∞ (smooth c R n X) :=
  ((scaled_density (radius_pos hR n)).smoothing X).comp (zoom_smooth _ _)

end InteriorZoom

end CNSAV.Domain
