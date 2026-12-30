import CNSAV.MassDominated
import CNSAV.GrowingCutoff
import CNSAV.ApproximateIdentity

/-! Density of compactly supported tests on the plane, including gradient convergence. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ} {hs : strong Ω ≤ bounded Ω}
variable {x y z : Whole Plane} {G H : Whole Tensor} {φ : Plane → ℝ} {f : Plane → Plane}
variable {c t : Plane} {s d : ℝ} {B : Radii Ω}

/-- Compact truncation of a smooth mass field with square-integrable
classical Jacobian. All estimates for the enlarging annuli use the
same mass and gradient majorants. -/
theorem smooth_truncate (hf : ContDiff ℝ ∞ f) (he : x =ᵐ[volume] f)
    (hg : wholeGradient x =ᵐ[volume] jacobian f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y ∈ planeSmooth, wholeFirst.size (y-x) < δ := by
  let a := fun n => taper (radiusSeq n) • f
  have hd (n) : ContDiff ℝ ∞ (a n) := (taper_kernel (radiusSeq_pos n)).smooth.smul hf
  have hc (n) : HasCompactSupport (a n) :=
    (taper_kernel (radiusSeq_pos n)).compact.smul_right
  have hm (n) : MemLp (a n) 2 volume := (hd n).continuous.memLp_of_hasCompactSupport (hc n)
  let y := fun n => (hm n).toLp _
  have hv (t : Plane) : ∀ᶠ n in atTop, a n =ᶠ[𝓝 t] f := by
    filter_upwards [radiusSeq_limit.eventually (taper_local t)] with n hn
    filter_upwards [hn] with z hz
    rw [show a n z=taper (radiusSeq n) z • f z from rfl,hz,Pi.one_apply,one_smul]
  have hi := (Lp.memLp x).ae_eq he
  have h₁ : Tendsto y atTop (𝓝 x) := by
    apply dominated_mass (fun n => (hm n).coeFn_toLp) he hi.norm
    · filter_upwards with n t
      rw [show a n t=_ from (Pi.smul_apply _ _ _),norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (taper_bound _ _)
    · intro t
      exact tendsto_const_nhds.congr' ((hv t).mono fun _ h => h.self_of_nhds.symm)
  have hj := (Lp.memLp (wholeGradient x)).ae_eq hg
  obtain ⟨C,_,hC⟩ := taper_derivative
  have hb : MemLp (fun t => 2*(‖jacobian f t‖+C*‖f t‖)) 2 volume :=
    (hj.norm.add (hi.norm.const_mul C)).const_mul _
  have h₂ : Tendsto (fun n => wholeGradient (y n)) atTop (𝓝 (wholeGradient x)) := by
    apply dominated_mass (a := fun n => jacobian (a n))
      (fun n => (smooth_first (hd n) (hc n) (hm n).coeFn_toLp).2) hg hb
    · filter_upwards [radiusSeq_limit.eventually (mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds zero_lt_one))] with n hn t
      exact taper_gradient hf (radiusSeq_pos n) (hC _ ⟨radiusSeq_pos n,hn⟩) t
    · intro t
      apply tendsto_const_nhds.congr'
      filter_upwards [hv t] with n hn
      unfold jacobian
      rw [hn.fderiv_eq]
  have h₃ : Tendsto (fun n => wholeFirst.size (y n-x)) atTop (𝓝 0) := by
    change Tendsto (fun n => ‖y n-x‖+‖wholeGradient (y n-x)‖) _ _
    simpa only [map_sub,add_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp h₁).add
      (tendsto_iff_norm_sub_tendsto_zero.mp h₂)
  obtain ⟨n,hn⟩ := (h₃.eventually (gt_mem_nhds hδ)).exists
  exact ⟨y n,⟨a n,hd n,hc n,(hm n).coeFn_toLp⟩,hn⟩

/-- Smooth compact approximation in H¹ by convolution followed by
a cutoff chosen at the requested accuracy. -/
theorem compact_first (hx : x ∈ wholeFirst.space) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y ∈ planeSmooth, wholeFirst.size (y-x) < δ := by
  obtain ⟨s,hp,hs⟩ := (eventually_mem_nhdsWithin.and
    ((regularize_first hx).eventually (gt_mem_nhds (half_pos hδ)))).exists
  have ht : 0 < s := hp
  rw [regularize_eq ht] at hs
  have a := (scaled_density ht).toKernel
  have hd : wholeGradient (a.mass x) =ᵐ[volume] jacobian (convolve (scaledDensity s) x) := by
    rw [a.commute hx,a.move_derivative hx]
    exact a.mass_ae _
  obtain ⟨y,hy,he⟩ := smooth_truncate (a.smoothing _) (a.mass_ae x) hd (half_pos hδ)
  have hm := (a.gradient x).1
  have h := wholeFirst.add _ (wholeFirst.space.sub_mem (smooth_subset_first hy) hm) _
    (wholeFirst.space.sub_mem hm hx)
  rw [sub_add_sub_cancel] at h
  exact ⟨y,hy,h.trans_lt ((add_lt_add he hs).trans_eq (add_halves _))⟩

/-- The actual smooth compact core of the plane is dense in H¹. -/
theorem first_core : Core wholeFirst planeSmooth := by
  intro x hx
  choose y hy ht using fun n => compact_first hx (radiusSeq_pos n)
  exact ⟨y,hy,squeeze_zero (fun _ => wholeFirst.nonneg _) (fun n => (ht n).le)
    (tendsto_nhds_of_tendsto_nhdsWithin radiusSeq_limit)⟩

end CNSAV.Domain
