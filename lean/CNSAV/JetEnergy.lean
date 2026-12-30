import CNSAV.Smoothing

/-! Unscaled derivative identities and the separate weighted integrals at arbitrary order. -/

namespace CNSAV.Paper.Flow
open MeasureTheory Set
open scoped RealInnerProductSpace

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {u₀ : V} {u : ℝ → V}
    {T C : ℝ} (f : Flow J B u₀ u)

include f

/-- Squaring the full binomial equation at any order gives the exact
unweighted derivative of the gradient square, including time zero. -/
theorem squared_equation (j : ℕ) (t : ℝ) :
    let v := fun i => iteratedDeriv i u
    let N := ∑ k ∈ Finset.range (j+1), (j.choose k : ℝ) • B (v k t) (v (j-k) t)
    ‖v (j+1) t+stokesOperator J (v j t)‖^2=‖N‖^2 ∧
    HasDerivAt (fun s => ‖J.symm (v j s)‖^2)
      (‖N‖^2-(‖stokesOperator J (v j t)‖^2+‖v (j+1) t‖^2)) t := by
  intro v N
  have e : v (j+1) t+stokesOperator J (v j t)= -N := f.jet_equation j t
  have es : ‖v (j+1) t+stokesOperator J (v j t)‖^2=‖N‖^2 := by rw [e,norm_neg]
  refine ⟨es,?_⟩
  have h := ((hasDerivAt_const t J.symm.toContinuousLinearMap).clm_apply
    (f.derivative j t)).norm_sq
  simp only [ContinuousLinearMap.zero_apply,zero_add,ContinuousLinearEquiv.coe_coe] at h
  rw [← es,norm_add_sq_real,real_inner_comm (stokesOperator J (v j t)) _,test_stokesOperator]
  convert h using 1
  unfold v
  ring

/-- The separate pointwise and integrated bounds through j imply one
supremum and two genuine finite integrals for the physical time powers. -/
theorem derivative_estimate (j : ℕ) (hT : 0 < T) (b : Bounds J u (j+1) T C) :
    let v := fun i => iteratedDeriv i u
    let G := fun s => ‖J.symm (v j s)‖^2
    let D := fun s => ‖stokesOperator J (v j s)‖^2+‖v (j+1) s‖^2
    let M := fun s => s^(2*j)*‖v j s‖^2+s^(2*j+1)*G s
    let H₁ := fun s => s^(2*j)*G s
    let F := fun s => s^(2*j+1)*D s
    IntervalIntegrable H₁ volume 0 T ∧ IntervalIntegrable F volume 0 T ∧
    sSup (M '' Ioc 0 T)+(∫ s in (0:ℝ)..T, H₁ s)+(∫ s in (0:ℝ)..T, F s) ≤ 3*C := by
  intro v G D M H₁ F
  have eh : H₁=gradSq J u j := by
    funext s
    simp only [H₁,G,v,gradSq,jet,map_smul,norm_smul,Real.norm_eq_abs,mul_pow,
      sq_abs,mul_comm 2 j,pow_mul]
  have ef : F=diss J u j := by
    funext s
    unfold F D
    rw [pow_succ s (2*j)]
    simp only [v,diss,rate,jet,map_smul,norm_smul,Real.norm_eq_abs,mul_pow,
      sq_abs,mul_comm 2 j,pow_mul]
    ring
  have em (s : ℝ) : M s=massSq u j s+s*gradSq J u j s := by
    unfold M G
    rw [pow_succ s (2*j)]
    simp only [v,gradSq,jet,massSq,map_smul,norm_smul,Real.norm_eq_abs,mul_pow,
      sq_abs,mul_comm 2 j,pow_mul]
    ring
  obtain ⟨_,hg,hf⟩ := f.densities j
  have hi : IntervalIntegrable H₁ volume 0 T := eh.symm ▸ hg.intervalIntegrable _ _
  have hd : IntervalIntegrable F volume 0 T := ef.symm ▸ hf.intervalIntegrable _ _
  refine ⟨hi,hd,?_⟩
  have sup : sSup (M '' Ioc 0 T) ≤ 2*C := by
    apply csSup_le ((nonempty_Ioc.mpr hT).image M)
    rintro _ ⟨s,hs,rfl⟩
    have ht : s ∈ Icc 0 T := ⟨hs.1.le,hs.2⟩
    rw [em,two_mul]
    exact add_le_add (b.mass j (Nat.lt_succ_self j) s ht) (b.grad j (Nat.lt_succ_self j) s ht)
  have total : (∫ s in (0:ℝ)..T, H₁ s)+(∫ s in (0:ℝ)..T, F s) ≤ C := by
    rw [← intervalIntegral.integral_add hi hd]
    apply le_trans _ (b.total T ⟨hT.le,le_rfl⟩)
    apply intervalIntegral.integral_mono_on hT.le (hi.add hd)
      ((f.cost_cont (j+1)).intervalIntegrable _ _)
    intro s hs
    rw [eh,ef,lowerCost,Finset.sum_range_succ]
    exact le_add_of_nonneg_left (cost_nonneg J u j hs.1)
  linarith only [sup,total]

end CNSAV.Paper.Flow
