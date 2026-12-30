import CNSAV.Reference

/-! Leibniz expansion and weighted real-variable energy identities for
arbitrary time derivatives of a semidiscrete Galerkin solution. -/

namespace CNSAV.Paper.Flow
open Finset
open scoped RealInnerProductSpace

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {u₀ : V} {u : ℝ → V}

section Leibniz
variable (f : Flow J B u₀ u)

omit [CompleteSpace V] in
private theorem pascal (j : ℕ) (v : ℕ → V) :
    (∑ k ∈ range (j+1), (j.choose k : ℝ) • (v k + v (k+1))) =
      ∑ k ∈ range (j+2), ((j+1).choose k : ℝ) • v k := by
  simp only [smul_add,sum_add_distrib]
  conv_rhs => rw [sum_range_succ']
  simp only [Nat.choose_succ_succ,Nat.cast_add,add_smul,sum_add_distrib,
    Nat.choose_zero_right,Nat.cast_one,one_smul]
  have eq : (∑ k ∈ range (j+1), (j.choose (k+1) : ℝ) • v (k+1)) + v 0 =
      ∑ k ∈ range (j+1), (j.choose k : ℝ) • v k := by
    have h := sum_range_succ' (fun k => (j.choose k : ℝ) • v k) (j+1)
    rw [sum_range_succ] at h
    simpa [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self _)] using h.symm
  rw [← eq]
  abel

include f

/-- Differentiation of a general binomial sum of the convective products
increments its order by one. -/
theorem product_derivative (j : ℕ) (s : ℝ) :
    HasDerivAt (fun x => ∑ k ∈ range (j+1), (j.choose k : ℝ) •
      B (iteratedDeriv k u x) (iteratedDeriv (j-k) u x))
      (∑ k ∈ range (j+2), ((j+1).choose k : ℝ) •
        B (iteratedDeriv k u s) (iteratedDeriv (j+1-k) u s)) s := by
  let v k := B (iteratedDeriv k u s) (iteratedDeriv (j+1-k) u s)
  rw [← pascal j v]
  refine HasDerivAt.fun_sum (A := fun k x => (j.choose k : ℝ) •
    B (iteratedDeriv k u x) (iteratedDeriv (j-k) u x)) ?_
  intro k hk
  have h := Nat.le_of_lt_succ (mem_range.mp hk)
  simp only [v, Nat.succ_sub h, Nat.add_sub_add_right]
  exact (ContinuousLinearMap.hasDerivAt_of_bilinear (B := B)
    (f.derivative k s) (f.derivative (j-k) s)).const_smul _

/-- The j-th time derivative solves the differentiated Galerkin equation
with all binomial coefficients and both end terms retained. -/
theorem jet_equation (j : ℕ) (s : ℝ) :
    iteratedDeriv (j+1) u s + stokesOperator J (iteratedDeriv j u s) =
      -(∑ k ∈ range (j+1), (j.choose k : ℝ) •
        B (iteratedDeriv k u s) (iteratedDeriv (j-k) u s)) := by
  induction j generalizing s with
  | zero =>
    rw [(f.derivative 0 s).unique (by simpa using f.ode s)]
    simp
    abel
  | succ j ih =>
    have left := (f.derivative (j+1) s).add
      ((hasDerivAt_const s (stokesOperator J)).clm_apply (f.derivative j s))
    have right := (f.product_derivative j s).neg
    have eq : (fun x => iteratedDeriv (j+1) u x+stokesOperator J (iteratedDeriv j u x)) =
        fun x => -(∑ k ∈ range (j+1), (j.choose k : ℝ) •
          B (iteratedDeriv k u x) (iteratedDeriv (j-k) u x)) := funext ih
    simp only [Pi.add_def, ContinuousLinearMap.zero_apply,zero_add] at left
    rw [eq] at left
    exact left.unique right

end Leibniz

/-- Scale the j-th time derivative by the integer power t^j. -/
noncomputable def jet (u : ℝ → V) (j : ℕ) (t : ℝ) := t^j • iteratedDeriv j u t

/-- Scale the next derivative by t^j, keeping the weight derivative separate. -/
noncomputable def rate (u : ℝ → V) (j : ℕ) (t : ℝ) := t^j • iteratedDeriv (j+1) u t

/-- Squared mass of the scaled derivative. -/
noncomputable def massSq (u : ℝ → V) (j : ℕ) (t : ℝ) := ‖jet u j t‖^2

/-- Dirichlet energy density of the scaled derivative. -/
noncomputable def gradSq (J : H ≃L[ℝ] V) (u : ℝ → V) (j : ℕ) (t : ℝ) := ‖J.symm (jet u j t)‖^2

/-- The two integrands in the squared differentiated equation, with the
extra power of time common to both terms. -/
noncomputable def diss (J : H ≃L[ℝ] V) (u : ℝ → V) (j : ℕ) (t : ℝ) :=
  t*(‖stokesOperator J (jet u j t)‖^2+‖rate u j t‖^2)

variable (f : Flow J B u₀ u)
include f

/-- The rescaling assigns the correct lower-order weight to each factor. -/
theorem scaled_equation (j : ℕ) (t : ℝ) :
    rate u j t + stokesOperator J (jet u j t) =
      -(∑ k ∈ range (j+1), (j.choose k : ℝ) • B (jet u k t) (jet u (j-k) t)) := by
  rw [rate,jet,map_smul,← smul_add,f.jet_equation,smul_neg,Finset.smul_sum]
  congr 1
  apply sum_congr rfl
  intro k hk
  have h := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [smul_comm]
  simp only [jet,map_smul,ContinuousLinearMap.smul_apply,smul_smul,← pow_add,
    Nat.sub_add_cancel h]


/-- The scaled time derivative is continuous through zero at fixed mesh size. -/
theorem jet_cont (j : ℕ) : Continuous (jet u j) :=
  (continuous_id.pow j).smul
    (continuous_iff_continuousAt.mpr fun x => (f.derivative j x).continuousAt)

/-- The scaled next derivative is also continuous at zero. -/
theorem rate_cont (j : ℕ) : Continuous (rate u j) :=
  (continuous_id.pow j).smul
    (continuous_iff_continuousAt.mpr fun x => (f.derivative (j+1) x).continuousAt)

/-- Continuity of the two pointwise energies and their dissipation densities. -/
theorem densities (j : ℕ) :
    Continuous (massSq u j) ∧ Continuous (gradSq J u j) ∧ Continuous (diss J u j) :=
  ⟨(f.jet_cont j).norm.pow 2,(J.symm.continuous.comp (f.jet_cont j)).norm.pow 2,
   continuous_id.mul ((((stokesOperator J).continuous.comp (f.jet_cont j)).norm.pow 2).add
     ((f.rate_cont j).norm.pow 2))⟩

/-- Differentiate the scaled curve away from the origin. -/
theorem jet_derivative (j : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (jet u j) (((j:ℝ)/t) • jet u j t + rate u j t) t := by
  have h := ((hasDerivAt_id' t).pow j).smul (f.derivative j t)
  have eq : (j:ℝ)*t^(j-1)*1 = (j:ℝ)/t*t^j := by
    cases j with
    | zero => simp
    | succ n => rw [pow_succ,Nat.add_sub_cancel]; field_simp
  simp only [Pi.pow_apply,eq,mul_smul] at h
  rw [add_comm] at h
  exact h

/-- Time-weight derivative in the mass test, before estimating the convection. -/
theorem mass_derivative (j : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (massSq u j)
      (2*j/t * massSq u j t + 2*⟪rate u j t,jet u j t⟫) t := by
  have h := (f.jet_derivative j ht).norm_sq
  rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    real_inner_comm (rate u j t) (jet u j t)] at h
  convert h using 1
  unfold massSq
  ring

/-- Squaring the differentiated equation pairs the Stokes image with
the time derivative, hence differentiates the weighted gradient norm. -/
theorem grad_derivative (j : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => s*gradSq J u j s)
      ((2*j+1)*gradSq J u j t + t*‖rate u j t+stokesOperator J (jet u j t)‖^2 -
        diss J u j t) t := by
  have h := (hasDerivAt_id' t).mul
    (((hasDerivAt_const t J.symm.toContinuousLinearMap).clm_apply (f.jet_derivative j ht)).norm_sq)
  simp only [ContinuousLinearMap.zero_apply,zero_add,ContinuousLinearEquiv.coe_coe,
    map_add,map_smul,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq] at h
  convert h using 1
  rw [norm_add_sq_real,real_inner_comm _ (rate u j t),test_stokesOperator]
  unfold diss gradSq
  field_simp
  ring

end CNSAV.Paper.Flow
