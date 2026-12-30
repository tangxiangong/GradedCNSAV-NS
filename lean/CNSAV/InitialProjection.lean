import CNSAV.StrongLimit

/-! Density of the inverse range and strong continuity at the projected initial velocity. -/

namespace CNSAV.Spatial
open Set Filter
open scoped RealInnerProductSpace Topology

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {K L P G : W →L[ℝ] W} {a t s δ C h : ℝ} {m n j : ℕ}
variable [CompleteSpace W]

/-- The projection of any ambient vector can be approximated in
mass by inverse images. The kernel condition replaces invertibility. -/
theorem Inverse.approximation (p : Inverse K P) (x : W) (hd : 0 < δ) :
    ∃ y, ‖P x-K y‖ < δ := by
  have eq := (ContinuousLinearMap.eq_adjoint_iff K K).mpr p.symmetric
  have h : P x ∈ (LinearMap.ker K)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [← p.orthogonal,p.kernel u hu,inner_zero_left]
  rw [K.orthogonal_ker,← eq] at h
  obtain ⟨_,⟨y,rfl⟩,he⟩ := Metric.mem_closure_iff.mp
    (show P x ∈ closure (LinearMap.range K : Set W) from h) δ hd
  exact ⟨y,by rwa [← dist_eq_norm]⟩

namespace Shifts
variable (u : Shifts K P)

/-- Strong convergence is Lipschitz at zero for the dense set of
right-hand sides in the range of the inverse. -/
theorem range_increment (ht : 0 < t) (y : W) :
    ‖u.limit 0 t (K y)-K y‖ ≤ ‖y‖*t := by
  let v := u.limit 0 t (K y)-K y
  have he : ‖v‖^2=⟪y,K (u.limit 0 t v)-K v⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => lhs; unfold v
    rw [inner_sub_left,u.symmetric ht,u.inverse.symmetric,u.inverse.symmetric,inner_sub_right]
  have h := (real_inner_le_norm y _).trans
    (mul_le_mul_of_nonneg_left (u.inverse_increment ht v) (norm_nonneg _))
  rw [← he,sq,mul_left_comm,← mul_assoc] at h
  change ‖v‖ ≤ ‖y‖*t
  rcases (norm_nonneg v).eq_or_lt with hh|hh
  · rw [← hh]; positivity
  exact le_of_mul_le_mul_left (by linarith only [h]) hh

/-- Extend to every projected datum using the common contraction
bound. There is no smoothness restriction on the original vector. -/
theorem projected_increment (x : W) (hd : 0 < δ) :
    ∃ a, 0 < a ∧ ∀ t, 0 < t → t < a → ‖u.limit 0 t (P x)-P x‖ < δ := by
  obtain ⟨y,hy⟩ := u.inverse.approximation x (by positivity : 0 < δ/3)
  refine ⟨(δ/3)/(1+‖y‖),by positivity,?_⟩
  intro t ht ha
  have h := (lt_div_iff₀ (by positivity : 0 < 1+‖y‖)).mp ha
  have h₁ := u.contraction ht (P x-K y)
  rw [map_sub] at h₁
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (u.limit 0 t (P x)) (u.limit 0 t (K y)) (P x)
  have h₃ := norm_sub_le_norm_sub_add_norm_sub (u.limit 0 t (K y)) (K y) (P x)
  rw [norm_sub_rev (K y) (P x)] at h₃
  linarith only [h,h₁,h₂,h₃,hy,ht,u.range_increment ht y]

end Shifts

end CNSAV.Spatial
