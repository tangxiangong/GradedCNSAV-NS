import CNSAV.Solvability
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The algebraic obstruction for convection evaluated at two old
velocities in the first step. This is the comparison in Proposition 3.3.
The sequence of spatial test fields is constructed in the paper. -/
namespace CNSAV.StartupLoss
open scoped RealInnerProductSpace

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- A single spatial test gives a lower bound on the squared Schur norm.
For the uncorrected load the test in the paper makes this bound arbitrarily large. -/
theorem test_bound (J : H ≃L[ℝ] V) {k ν : ℝ} {G w : V}
    (hk : 0 ≤ k) (hν : 0 ≤ ν) (hw : stokesShift J ν k w=G) (v : V) :
    ⟪G,v⟫^2 ≤ ⟪G,w⟫*(‖v‖^2+k*ν*‖J.symm v‖^2) := by
  by_cases hv : v=0
  · simp [hv]
  let L := stokesShift J ν k
  let a := ⟪L v,v⟫
  let b := ⟪G,v⟫
  have ha : 0 < a := (pow_pos (norm_pos_iff.mpr hv) 2).trans_le
    (stokesShift_coercive J hk hν v)
  have he : ‖v‖^2+k*ν*‖J.symm v‖^2=a := by
    change _ = ⟪v+(k*ν) • stokesOperator J v,v⟫
    rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,stokesOperator_energy]
  have hp := (sq_nonneg _).trans (stokesShift_coercive J hk hν (a • w-b • v))
  have hcross := stokesShift_symmetric J ν k v w
  rw [hw,real_inner_comm G v] at hcross
  simp only [map_sub,map_smul,hw,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right,hcross] at hp
  rw [he]
  apply le_of_mul_le_mul_left _ ha
  dsimp only [a,b,L] at hp ⊢
  linarith only [hp]

/-- The first Euler endpoint in the unmodified SAV recurrence is bounded
by the Schur fraction in the paper. No positivity of this endpoint is used. -/
theorem euler_fraction [FiniteDimensional ℝ V] (J : H ≃L[ℝ] V)
    {old u G w : V} {s k ν γ β : ℝ} (hk : 0 < k) (hν : 0 ≤ ν)
    (hγ : 0 ≤ γ) (hβ : 0 < β) (hw : stokesShift J ν k w=G)
    (first : Step 1 1 k ν γ β (stokesOperator J).toLinearMap G u old s 1) :
    let x := k*β*Real.sqrt ⟪G,w⟫
    |s| * (1+x^2) ≤ 1+x*‖old‖ := by
  intro x
  obtain ⟨inj,surj⟩ := stokesShift_bijective J hk.le hν
  obtain ⟨a,ha⟩ := surj old
  have stage := (step_iff_stage zero_lt_one zero_lt_one).mp first
  simp only [one_mul,CNSAV.stage,one_smul,sub_self,zero_smul,add_zero,scalarStage,zero_mul] at stage
  have h := ((sav_elimination _ k k γ β 1 old G a w hk.le hk.le hγ
    (stokesShift_coercive J hk.le hν) inj ha hw (u,s)).mp stage).1
  have hw₀ := stokesShift_coercive J hk.le hν w
  rw [hw] at hw₀
  have hD := (sq_nonneg ‖w‖).trans hw₀
  have hnorm : ‖w‖ ≤ Real.sqrt ⟪G,w⟫ := (Real.le_sqrt (norm_nonneg _) hD).mpr hw₀
  have hpair := stokesShift_symmetric J ν k w a
  rw [hw,ha] at hpair
  have hc : |⟪G,a⟫| ≤ Real.sqrt ⟪G,w⟫*‖old‖ := by
    rw [hpair]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
  have hd : 0 < 1+k*γ+k*k*β^2*⟪G,w⟫ := by positivity
  have he : x^2=k*k*β^2*⟪G,w⟫ := by
    unfold x
    rw [mul_pow,Real.sq_sqrt hD]
    ring
  change s = (1+k*β*⟪G,a⟫)/(1+k*γ+k*k*β^2*⟪G,w⟫) at h
  have fe := congrArg abs ((eq_div_iff hd.ne').mp h)
  rw [abs_mul,abs_of_pos hd] at fe
  have hn := abs_add_le (1:ℝ) (k*β*⟪G,a⟫)
  rw [abs_one,abs_mul,abs_of_pos (mul_pos hk hβ)] at hn
  rw [he]
  unfold x
  linarith only [fe,hn,mul_le_mul_of_nonneg_left hc (mul_pos hk hβ).le,
    mul_nonneg (abs_nonneg s) (mul_nonneg hk.le hγ)]

/-- With a sufficiently large first-step Schur norm, the first scalar
jump bounds every later scalar by half the minimum exact value a.
The premise on later steps is just the joint energy inequality. -/
theorem persistent_loss [FiniteDimensional ℝ V] (J : H ≃L[ℝ] V)
    {old u G w : V} {s k ν γ β a r : ℝ} (hk : 0 < k) (hν : 0 ≤ ν)
    (hγ : 0 ≤ γ) (hβ : 0 < β) (hw : stokesShift J ν k w=G)
    (first : Step 1 1 k ν γ β (stokesOperator J).toLinearMap G u old s 1)
    (ha : 0 < a) (ha₁ : a ≤ 1) (mass : ‖old‖ ≤ a/4)
    (large : 16*(1+‖old‖) ≤ a^2*(k*β*Real.sqrt ⟪G,w⟫))
    (later : r^2 ≤ ‖u‖^2+s^2) : |r| ≤ a/2 := by
  let x := k*β*Real.sqrt ⟪G,w⟫
  have h := euler_fraction J hk hν hγ hβ hw first
  change |s| * (1+x^2) ≤ 1+x*‖old‖ at h
  have hx₀ : 0 ≤ x := by unfold x; positivity
  change 16*(1+‖old‖) ≤ a^2*x at large
  have hx : 1 ≤ x := by
    have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le ha₁ 2) hx₀
    linarith only [large,h₁,norm_nonneg old]
  have hs : |s| ≤ a^2/16 := by
    apply le_of_mul_le_mul_right _ (show 0 < x^2 by nlinarith)
    linarith only [h,hx,abs_nonneg s,mul_le_mul_of_nonneg_right large hx₀]
  have he := first.energy
  simp only [CNSAV.stage,scalarStage,one_smul,one_mul,sub_self,zero_smul,zero_mul,add_zero,
    ContinuousLinearMap.coe_coe,stokesOperator_energy] at he
  have hp : 0 ≤ 2*k*(ν*‖J.symm u‖^2+γ*s^2) := by positivity
  apply (sq_le_sq₀ (abs_nonneg r) (by positivity)).mp
  rw [sq_abs]
  linarith only [he,hp,later,sq_nonneg ‖u-old‖,pow_le_pow_left₀ (norm_nonneg _) mass 2,
    hs,le_abs_self s,sq_nonneg s,sq_nonneg a]

end CNSAV.StartupLoss
