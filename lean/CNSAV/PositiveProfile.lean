import CNSAV.ProfilePair

/-! A nonnegative test stream strictly inside the first
quadrant yields a positive self-advection pairing. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {φ ψ : Plane → ℝ} {f k : Plane → Plane}
open Metric
variable {c d : Plane} {r s : ℝ}

/-- A closed bump support fits in the first quadrant of the open
half disk and avoids the axes. -/
theorem quadrant_bump :
    ∃ c : Plane, ∃ β : ContDiffBump c,
      ∀ x ∈ tsupport β, x ∈ ball (0:Plane) (1/2) ∧ 0 < x 0 ∧ 0 < x 1 := by
  let c : Plane := !₂[1/8,1/8]
  have hc : c ∈ ball (0:Plane) (1/2) := by
    rw [mem_ball,dist_zero_right]
    apply (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
    norm_num [c]
  have hm : {x : Plane | x ∈ ball (0:Plane) (1/2) ∧ 0 < x 0 ∧ 0 < x 1} ∈ 𝓝 c := by
    have h₁ := (coord_smooth 0).continuous.continuousAt (x := c)
    have h₂ := (coord_smooth 1).continuous.continuousAt (x := c)
    exact inter_mem (isOpen_ball.mem_nhds hc)
      (inter_mem (h₁ (Ioi_mem_nhds (show 0 < c 0 by norm_num [c])))
        (h₂ (Ioi_mem_nhds (show 0 < c 1 by norm_num [c]))))
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp hm
  let β : ContDiffBump c := ⟨r/4,r/2,by positivity,by linarith⟩
  refine ⟨c,β,?_⟩
  rw [β.tsupport_eq]
  exact fun _ hx => hh (closedBall_subset_ball (show r/2 < r by linarith) hx)

/-- Both smooth solenoidal profiles exist with strictly positive
pairing. The lower bound uses positivity of volume on nonempty
open sets, applied at the center of the second bump. -/
theorem positive_profiles :
    ∃ f k : Plane → Plane, Profile f ∧ Profile k ∧ 0 < profilePair f k := by
  obtain ⟨f,hf,he⟩ := cutoff_profile
  obtain ⟨c,β,hβ⟩ := quadrant_bump
  have hs : tsupport β ⊆ ball (0:Plane) (1/2) := fun x hx => (hβ x hx).1
  have ht : TestOn univ β := ⟨β.contDiff,β.hasCompactSupport,subset_univ _⟩
  refine ⟨f,clockwise β,hf,profile_of_stream ht.1 (hs.trans
    (ball_subset_ball (by norm_num))),?_⟩
  rw [cutoff_pair he ht hs]
  have h₁ : Continuous (fun x : Plane => β x*(4*x 0*x 1)) :=
    ht.1.continuous.mul ((continuous_const.mul (coord_smooth 0).continuous).mul
      (coord_smooth 1).continuous)
  apply integral_pos_of_integrable_nonneg_nonzero (x := c) h₁
    (h₁.integrable_of_hasCompactSupport ht.2.1.mul_right)
  · intro x
    change 0 ≤ β x*(4*x 0*x 1)
    by_cases hx : β x=0
    · simp [hx]
    obtain ⟨_,h₂,h₃⟩ := hβ x (subset_closure hx)
    exact mul_nonneg β.nonneg (by positivity)
  · have h₀ : β c=1 := β.one_of_mem_closedBall (mem_closedBall_self β.rIn_pos.le)
    obtain ⟨_,h₂,h₃⟩ := hβ c (subset_closure (show β c ≠ 0 by rw [h₀]; norm_num))
    rw [h₀]
    positivity

end CNSAV.Domain
