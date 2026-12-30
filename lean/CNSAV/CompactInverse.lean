import CNSAV.WeakSelection

/-! Compactness of the stationary inverse and strong convergence on bounded, weakly selected loads. -/

namespace CNSAV.Domain
open Spatial Filter Set Metric
open scoped RealInnerProductSpace ENNReal ContDiff Topology

namespace GalerkinLimit
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {K P : W →L[ℝ] W} {D : ℕ → W →L[ℝ] W} {F : Ultrafilter ℕ}
    {x y : W} {X Y : ℕ → W} {s t a C M : ℝ}

omit [CompleteSpace W] in
/-- A linear map factoring through a finite-dimensional real normed
space is compact. Only the image of a unit ball is needed. -/
theorem finite_inverse {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (i : V →L[ℝ] W) (A : W →L[ℝ] V) :
    IsCompactOperator (i.comp A) := by
  haveI := FiniteDimensional.proper ℝ V
  apply (isCompactOperator_iff_image_closedBall_subset_compact (i.comp A).toLinearMap zero_lt_one).mpr
  refine ⟨i '' closedBall 0 ‖A‖,(isCompact_closedBall _ _).image i.continuous,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  rw [mem_closedBall,dist_zero_right] at hz
  refine ⟨A z,?_,rfl⟩
  rw [mem_closedBall,dist_zero_right]
  exact (A.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hz)

omit [CompleteSpace W] in
/-- The compact inverse turns weak convergence on a bounded set into
strong convergence along the same filter. Self-adjointness identifies
the limit without any additional subsequence. -/
theorem compact_limit (hc : IsCompactOperator K) (hk : Inverse K P)
    (hb : ∀ n, ‖X n‖ ≤ M)
    (hx : ∀ z, Tendsto (fun n => ⟪X n,z⟫) (F : Filter ℕ) (𝓝 ⟪x,z⟫)) :
    Tendsto (fun n => K (X n)) (F : Filter ℕ) (𝓝 (K x)) := by
  have hs : IsCompact (closure (K '' closedBall (0 : W) M)) :=
    IsCompactOperator.isCompact_closure_image_closedBall (f := K.toLinearMap) hc M
  obtain ⟨y,_,hy⟩ := select_compact (f := fun n => K (X n)) F hs fun n =>
    subset_closure ⟨X n,by rw [mem_closedBall,dist_zero_right]; exact hb n,rfl⟩
  have he : y=K x := by
    apply ext_inner_right ℝ
    intro z
    have ht := hy.inner (𝕜 := ℝ) (tendsto_const_nhds (x := z))
    simp only [hk.symmetric] at ht ⊢
    exact tendsto_nhds_unique ht (hx _)
  rwa [← he]

/-- Discrete inverse convergence is uniform on every bounded family of
loads even when the loads themselves do not converge strongly. -/
theorem inverse_limit (hc : IsCompactOperator K) (hk : Inverse K P)
    (hd : Tendsto D atTop (𝓝 K)) (hb : ∀ n, ‖X n‖ ≤ M) :
    ∃ x, ‖x‖ ≤ M ∧ Tendsto (fun n => D n (X n)) (along : Filter ℕ) (𝓝 (K x)) := by
  obtain ⟨x,hx,hw⟩ := weak_limit along hb
  have ht := compact_limit hc hk hb hw
  have he : Tendsto (fun n => (D n-K) (X n)) (along : Filter ℕ) (𝓝 0) := by
    have h := ((hd.sub_const K).norm.mul_const M).mono_left along_le
    rw [sub_self,norm_zero,zero_mul] at h
    exact squeeze_zero_norm (fun n => ((D n-K).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hb n) (norm_nonneg _))) h
  refine ⟨x,hx,?_⟩
  simpa only [ContinuousLinearMap.sub_apply,sub_add_cancel,zero_add] using he.add ht

end GalerkinLimit

end CNSAV.Domain
