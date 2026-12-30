import CNSAV.CubicStream

/-! Localization of the cubic velocity and the curl pairing.
A smooth cutoff equal to one on a half disk preserves the computed
force on the whole support of the second stream. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {φ ψ : Plane → ℝ} {f k : Plane → Plane}
open Metric
variable {c d : Plane} {r s : ℝ}

/-- Locality of the rotated gradient on open sets. -/
theorem clockwise_local (h : φ =ᶠ[𝓝 c] ψ) :
    clockwise φ =ᶠ[𝓝 c] clockwise ψ :=
  h.eventuallyEq_nhds.mono (fun x hx => by rw [clockwise,clockwise,hx.fderiv_eq])

/-- A fixed smooth solenoidal velocity, agreeing with the cubic
stream field on the open half disk. -/
theorem cutoff_profile :
    ∃ f, Profile f ∧ ∀ x ∈ ball (0:Plane) (1/2),
      multiply (f x) (jacobian f x)= !₂[forceX x,forceY x] := by
  let β : ContDiffBump (0:Plane) := ⟨1/2,3/4,by norm_num,by norm_num⟩
  let η := (β : Plane → ℝ)*cubicStream
  have hs : tsupport η ⊆ ball 0 1 := by
    apply tsupport_mul_subset_left.trans
    rw [β.tsupport_eq]
    exact closedBall_subset_ball (show (3:ℝ)/4 < 1 by norm_num)
  refine ⟨clockwise η,profile_of_stream (β.contDiff.mul cubic_smooth) hs,?_⟩
  intro x hx
  have he : η =ᶠ[𝓝 x] cubicStream := by
    filter_upwards [isOpen_ball.mem_nhds hx] with a ha
    rw [show η a=β a*cubicStream a from rfl,β.one_of_mem_closedBall (ball_subset_closedBall ha),
      one_mul]
  have hv := clockwise_local he
  rw [cubic_velocity] at hv
  have hj : jacobian (clockwise η) x=jacobian swirl x := by
    ext ⟨i,j⟩
    rw [jacobian_apply,jacobian_apply,hv.fderiv_eq]
  rw [hj,hv.eq_of_nhds,cubic_force]

/-- Scalar derivative against a compactly supported test in the
form needed by both terms of the curl computation. -/
theorem stream_parts (hφ : TestOn univ φ) (hψ : ContDiff ℝ ∞ ψ) (v : Plane) :
    (∫ x, fderiv ℝ φ x v*ψ x)= -(∫ x, φ x*fderiv ℝ ψ x v) :=
  by rw [classical_partial hψ v φ hφ,neg_neg]

/-- Integration by parts in the two coordinates for a compactly
supported stream test. -/
theorem force_pair (hφ : TestOn univ φ) :
    (∫ x, ⟪(!₂[forceX x,forceY x] : Plane),clockwise φ x⟫)=
      ∫ x, φ x*(4*x 0*x 1) := by
  have h₁ : ContDiff ℝ ∞ forceX := contDiff_const.mul ((coord_smooth 0).pow 3)
  have h₂ : ContDiff ℝ ∞ forceY :=
    (contDiff_const.mul ((coord_smooth 0).pow 2)).mul (coord_smooth 1)
  have hi (ψ : Plane → ℝ) (he : ContDiff ℝ ∞ ψ) (i : Fin 2) :
      Integrable (fun x => fderiv ℝ φ x (axis i)*ψ x) := by
    have h := (hφ.1.continuous_fderiv (by simp)).clm_apply (continuous_const (y := axis i))
    exact (h.mul he.continuous).integrable_of_hasCompactSupport
      ((hφ.2.1.fderiv_apply ℝ (axis i)).mul_right)
  have hj (ψ : Plane → ℝ) (he : ContDiff ℝ ∞ ψ) (i : Fin 2) :
      Integrable (fun x => φ x*fderiv ℝ ψ x (axis i)) :=
    (hφ.1.continuous.mul ((he.continuous_fderiv (by simp)).clm_apply
      (continuous_const (y := axis i)))).integrable_of_hasCompactSupport hφ.2.1.mul_right
  have h (x : Plane) : ⟪(!₂[forceX x,forceY x] : Plane),clockwise φ x⟫=
      fderiv ℝ φ x (axis 1)*forceX x-fderiv ℝ φ x (axis 0)*forceY x := by
    simp [clockwise,PiLp.inner_apply,Fin.sum_univ_two,sub_eq_add_neg]
  simp_rw [h,← cubic_curl,mul_sub]
  rw [integral_sub (hi _ h₁ 1) (hi _ h₂ 0),integral_sub (hj _ h₂ 0) (hj _ h₁ 1),
    stream_parts hφ h₁,stream_parts hφ h₂]
  ring

/-- Evaluation of the whole-plane integral using just the local
force on the support of the second stream. -/
theorem cutoff_pair (hf : ∀ x ∈ ball (0:Plane) (1/2),
    multiply (f x) (jacobian f x)= !₂[forceX x,forceY x]) (hφ : TestOn univ φ)
    (hs : tsupport φ ⊆ ball 0 (1/2)) :
    profilePair f (clockwise φ)=∫ x, φ x*(4*x 0*x 1) := by
  rw [← force_pair hφ]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ ball (0:Plane) (1/2)
  · rw [hf x hx]
  have he : clockwise φ x=0 := by
    by_contra hn
    exact hx (hs (clockwise_support φ (subset_closure hn)))
  rw [he,inner_zero_right,inner_zero_right]

end CNSAV.Domain
