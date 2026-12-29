import CNSAV.ErrorEquation
import CNSAV.Continuation

/-! The usual extrapolated CN–SAV equations on the part of the
partition after the Oseen solve is discontinued. -/
namespace CNSAV.Paper
open scoped RealInnerProductSpace BigOperators
open LocalLoad

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Joint kinetic and SAV error at a node. -/
noncomputable def joint (e : ℕ → V) (z : ℕ → ℝ) (i : ℕ) := ‖e i‖^2+(z i)^2

/-- Part of the velocity load independent of the new scalar error. -/
noncomputable def lateLoad (J : H ≃L[ℝ] V) (Z M F G : V) (ε : ℝ) :=
  correctedMean J Z M F-G-ε • G

/-- After prediction ends, the momentum error and the scalar error
have exactly opposite work in their joint energy balance. -/
theorem tail_balance {N cut : ℕ} {t : ℕ → ℝ} {γ : ℝ} {u₀ : V}
    {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {U P : ℕ → V} {S : ℕ → ℝ}
    {ref M F : ℕ → V} (sol : WeightedTrajectory N cut t 1 γ u₀ J B U P S)
    {n : ℕ} (hc : cut ≤ n) (hn : n < N) (sem : Integrated J t ref M F n) :
    let e := err U ref
    let z := SAV.error γ t S
    let k := t (n+1)-t n
    let W := stageValue cut t e (n+1)
    let Z := stageValue cut t ref (n+1)
    let G := convectionLoad B t U P n
    let Y := history t U n
    let q := scalarStage (1/2) (z (n+1)) (z n)
    let f := lateLoad J Z (M n) (F n) G (SAV.offset γ t n)
    let d := k*beta γ t n*⟪G,Z-Y⟫-SAV.defect γ t n
    joint e z (n+1)-joint e z n+2*k*(‖J.symm W‖^2+γ*q^2)=
      2*k*⟪f,W⟫+2*d*q := by
  intro e z k W Z G Y q f d
  have hw : savWeight n=1/2 := by
    rw [savWeight,if_neg (not_lt.mpr (sol.starts.trans hc))]
  have hv : velocityWeight cut t n=1/2 := by
    rw [velocityWeight,if_neg (not_lt.mpr hc)]
  have hW : W=stage (1/2) (e (n+1)) (e n) := by
    simp only [W,stageValue,Nat.add_sub_cancel,hv]
  have hQ : stage (velocityWeight cut t n) (U (n+1)) (U n)=W+Z := by
    unfold W Z e
    rw [stage_sub,sub_add_cancel,stageValue,Nat.add_sub_cancel]
  have hG : ⟪G,Y⟫=0 := by
    unfold G Y convectionLoad
    rw [sol.extrapolate n hc hn,sol.skew]
  have hχ : SAV.deviation γ t S n=beta γ t n*q+SAV.offset γ t n := by
    unfold q z SAV.deviation SAV.offset SAV.sample SAV.error
    rw [hw]
    unfold scalarStage
    ring
  have hvect := momentum_error J (sol.advance n hn) sem
  have he := congrArg (fun v : V => ⟪v,W⟫) hvect
  change ⟪e (n+1)-e n+k • stokesOperator J W,W⟫ =
    ⟪k • (correctedMean J Z (M n) (F n)-(1+SAV.deviation γ t S n) • G),W⟫ at he
  rw [inner_add_left,real_inner_smul_left,stokesOperator_energy,real_inner_smul_left,
    inner_sub_left,inner_sub_left,real_inner_smul_left,← inner_sub_left,hχ] at he
  have hpol : 2*⟪e (n+1)-e n,W⟫=‖e (n+1)‖^2-‖e n‖^2 := by
    rw [hW,polarization]; ring
  have hscalar : z (n+1)-z n+k*γ*q=d+k*beta γ t n*⟪G,W⟫ := by
    have hs := (sol.advance n hn).scalar
    rw [hQ,inner_add_right] at hs
    unfold d
    rw [inner_sub_right,hG]
    unfold q z SAV.defect SAV.sample SAV.error
    rw [hw] at hs ⊢
    unfold scalarStage at hs ⊢
    unfold k G
    linear_combination hs
  have hsq : 2*(z (n+1)-z n)*q=z (n+1)^2-z n^2 := by unfold q scalarStage; ring
  unfold joint f lateLoad
  rw [inner_sub_left,inner_sub_left,real_inner_smul_left]
  linear_combination 2*he + 2*q*hscalar - hpol - hsq

/-- Young's inequality for the two remaining right-hand sides. The
integrated scalar truncation error does not require division by k. -/
theorem tail_young (J : H ≃L[ℝ] V) (W f : V) {k γ q d L L₀ : ℝ}
    (hk : 0 < k) (hγ : 0 < γ)
    (balance : L-L₀+2*k*(‖J.symm W‖^2+γ*q^2)=2*k*⟪f,W⟫+2*d*q) :
    L-L₀+k*(‖J.symm W‖^2+γ*q^2) ≤ k*(negativeNorm J f)^2+d^2/(k*γ) := by
  have h₁ := (le_abs_self _).trans (pairing J f W)
  have h₂ := mul_le_mul_of_nonneg_left h₁ hk.le
  have h₃ := mul_nonneg hk.le (sq_nonneg (negativeNorm J f-‖J.symm W‖))
  have h₄ : 2*d*q ≤ k*γ*q^2+d^2/(k*γ) := by
    apply le_of_mul_le_mul_left _ (mul_pos hk hγ)
    rw [mul_add (k*γ) (k*γ*q^2),mul_div_cancel₀ _ (mul_pos hk hγ).ne']
    linarith only [sq_nonneg (k*γ*q-d)]
  linarith only [balance,h₂,h₃,h₄]

/-- A constant for the two CN residuals. It includes only the analytic
positive-time bounds R, the shift γ, and the endpoint exponential. -/
noncomputable def lateConstant (R γ : ℝ) :=
  3*((R+γ^2*R)^2+(Real.exp 1*R+2*γ^3)^2/γ)

/-- The two analytic bounds on the mean convection and its work give
the step estimate of the paper with the actual exponential defects. -/
theorem tail_residual (J : H ≃L[ℝ] V) (C G : V) {a u v k γ R b ε δ work : ℝ}
    (hk : 0 < k) (hγ : 0 < γ) (hR : 0 ≤ R) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : a=u+v+k^2) (hb : 1 ≤ b) (hb₁ : b ≤ Real.exp 1)
    (hε : |ε| ≤ (k*γ)^2) (hδ : |δ| ≤ 2*(k*γ)^3)
    (load : negativeNorm J (C-G) ≤ R*a)
    (force : negativeNorm J G ≤ R) (error : |work| ≤ R*a) :
    k*(negativeNorm J (C-G-ε • G))^2+(k*b*work-δ)^2/(k*γ) ≤
      lateConstant R γ*k*(u^2+v^2+k^4) := by
  have h₀ : k^2 ≤ a := by rw [ha]; linarith
  have hε' := mul_le_mul hε force (norm_nonneg _) (sq_nonneg _)
  have hh := negative_sub J (C-G) (ε • G)
  rw [negative_smul] at hh
  have h₁ : negativeNorm J (C-G-ε • G) ≤ (R+γ^2*R)*a := by
    have h := mul_le_mul_of_nonneg_right h₀ (show 0 ≤ γ^2*R by positivity)
    linarith only [hh,hε',load,h]
  have hb₀ : 0 ≤ b := by linarith
  have he := abs_sub (k*b*work) δ
  rw [abs_mul,abs_of_nonneg (mul_nonneg hk.le hb₀)] at he
  have h₂ : |k*b*work-δ| ≤ k*(Real.exp 1*R+2*γ^3)*a := by
    have h := mul_le_mul_of_nonneg_right h₀ (show 0 ≤ 2*k*γ^3 by positivity)
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hb₁ hk.le) error
      (abs_nonneg _) (by positivity)
    linarith only [h,he,hmul,hδ]
  have he₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (show 0 ≤ negativeNorm J (C-G-ε • G) from norm_nonneg _) h₁ 2) hk.le
  have he₂ := div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h₂ 2)
    (mul_nonneg hk.le hγ.le)
  rw [sq_abs] at he₂
  have hsq : a^2 ≤ 3*(u^2+v^2+k^4) := by
    rw [ha]
    nlinarith only [sq_nonneg (u-v),sq_nonneg (u-k^2),sq_nonneg (v-k^2)]
  apply (add_le_add he₁ he₂).trans
  calc
    _ = k*((R+γ^2*R)^2+(Real.exp 1*R+2*γ^3)^2/γ)*a^2 := by
      field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_left hsq (by positivity :
      0 ≤ k*((R+γ^2*R)^2+(Real.exp 1*R+2*γ^3)^2/γ))).trans_eq (by unfold lateConstant; ring)

/-- Positive-time bounds on the extrapolation and mean defects, evaluated
from the two preceding velocities and the reference solution only. -/
def TailInputs (J : H ≃L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] V)
    (cut : ℕ) (t : ℕ → ℝ) (U ref M F : ℕ → V) (R : ℝ) (n : ℕ) : Prop :=
  let Y := history t U n
  let G := B Y Y
  let Z := stageValue cut t ref (n+1)
  let C := correctedMean J Z (M n) (F n)
  let a := ‖err U ref n‖+‖err U ref (n-1)‖+(t (n+1)-t n)^2
  negativeNorm J (C-G) ≤ R*a ∧ negativeNorm J G ≤ R ∧ |⟪G,Z-Y⟫| ≤ R*a

/-- The late joint inequality from the actual two extrapolated factors
and the measured scalar work. -/
theorem tail_step {N cut : ℕ} {t : ℕ → ℝ} {γ R : ℝ} {u₀ : V}
    {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {U P : ℕ → V} {S : ℕ → ℝ}
    {ref M F : ℕ → V} (sol : WeightedTrajectory N cut t 1 γ u₀ J B U P S)
    {n : ℕ} (hc : cut ≤ n) (hn : n < N) (hγ : 0 < γ) (hT : γ*t (n+1) ≤ 1)
    (hR : 0 ≤ R) (sem : Integrated J t ref M F n)
    (localData : TailInputs J B cut t U ref M F R n) :
    let e := err U ref
    let z := SAV.error γ t S
    let k := t (n+1)-t n
    let W := stageValue cut t e (n+1)
    let L := joint e z
    let q := scalarStage (1/2) (z (n+1)) (z n)
    L (n+1)-L n+k*(‖J.symm W‖^2+γ*q^2) ≤
      lateConstant R γ*k*(L n+L (n-1)+k^4) := by
  intro e z k W L q
  have ht := sol.inc n hn
  have hk := sub_pos.mpr ht
  have hs := sol.time_nonneg hn.le
  have hb := SAV.beta_bounds hγ.le hs ht.le hT
  obtain ⟨hε,hδ⟩ := SAV.consistency hγ.le hs ht.le hT
  rw [if_neg (not_lt.mpr (sol.starts.trans hc))] at hδ
  have he := tail_balance sol hc hn sem
  dsimp only [lateLoad,convectionLoad] at he
  rw [sol.extrapolate n hc hn] at he
  have hr := tail_young J _ _ hk hγ he
  obtain ⟨h₁,h₂,h₃⟩ := localData
  have hd := tail_residual J _ _ hk hγ hR (norm_nonneg (e n)) (norm_nonneg (e (n-1)))
    rfl hb.1 hb.2 hε hδ h₁ h₂ h₃
  refine (hr.trans hd).trans ?_
  have hl : 0 ≤ lateConstant R γ := by unfold lateConstant; positivity
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hl hk.le)
  unfold L joint
  linarith only [sq_nonneg (z n),sq_nonneg (z (n-1))]

/-- Tail energy includes the prefix dissipation measured from the last
predicted node. The constant τ⁴ pays for the sum of fifth powers of steps. -/
noncomputable def tailEnergy (cut : ℕ) (J : H ≃L[ℝ] V) (t : ℕ → ℝ)
    (e : ℕ → V) (z : ℕ → ℝ) (τ : ℝ) (i : ℕ) :=
  joint e z i+τ^4+∑ n ∈ Finset.Ioc cut i, k t n*‖J.symm (stageValue cut t e n)‖^2

omit [CompleteSpace H] [CompleteSpace V] in
/-- Bound the current endpoint and all gradients accumulated on the CN
tail. The result also holds for a tail of zero length. -/
theorem tail_prefix (cut m : ℕ) (J : H ≃L[ℝ] V) (t : ℕ → ℝ)
    (e : ℕ → V) (z : ℕ → ℝ) {τ D L : ℝ} (hc : 1 ≤ cut) (hcm : cut ≤ m)
    (hD : 0 ≤ D) (hL : 0 ≤ L) (zero : t 0=0) (inc : ∀ i < m, t i < t (i+1))
    (maxStep : ∀ i < m, t (i+1)-t i ≤ τ)
    (starts : ∀ i, cut-1 ≤ i → i ≤ cut → joint e z i+τ^4 ≤ D*τ^4)
    (bound : ∀ i, cut ≤ i → i < m →
      let k := t (i+1)-t i
      joint e z (i+1)-joint e z i+k*‖J.symm (stageValue cut t e (i+1))‖^2 ≤
        L*k*(joint e z i+joint e z (i-1)+k^4)) :
    tailEnergy cut J t e z τ m ≤ D*τ^4*Real.exp (2*L*t m) := by
  let A := tailEnergy cut J t e z τ
  have nonneg (i : ℕ) (hi : i ≤ m) : 0 ≤ t i := zero.ge.trans (nodes_mono inc (Nat.zero_le _) hi)
  have lower (i : ℕ) (hi : i ≤ m) : joint e z i+τ^4 ≤ A i := by
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun j hj => ?_)
    obtain ⟨hj₀,hj₁⟩ := Finset.mem_Ioc.mp hj
    have hk : 0 ≤ k t j := sub_nonneg.mpr (nodes_mono inc (Nat.sub_le _ _) (hj₁.trans hi))
    exact mul_nonneg hk (sq_nonneg _)
  have all (i : ℕ) (lo : cut-1 ≤ i) (hi : i ≤ m) :
      A i ≤ D*τ^4*Real.exp (2*L*t i) := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases early : i ≤ cut
      · have he : A i=joint e z i+τ^4 := by
          simp [A,tailEnergy,Finset.Ioc_eq_empty_of_le early]
        have ht := nonneg i hi
        rw [he]
        exact (starts i lo early).trans (le_mul_of_one_le_right
          (by positivity) (Real.one_le_exp_iff.mpr (by positivity)))
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      have hn : cut ≤ n := by omega
      have hstep := bound n hn hi
      have ht := inc n hi
      have hk := sub_nonneg.mpr ht.le
      have prev := ih n (by omega) (by omega) (by omega)
      have prev₂ := ih (n-1) (by omega) (by omega) (by omega)
      have htime := nodes_mono inc (Nat.sub_le n 1) (by omega)
      let P := D*τ^4*Real.exp (2*L*t n)
      have hp : 0 ≤ P := by unfold P; positivity
      have h₁ : joint e z n+τ^4 ≤ P := (lower n (by omega)).trans prev
      have h₂ : joint e z (n-1)+τ^4 ≤ P := (lower (n-1) (by omega)).trans
        (prev₂.trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htime (by positivity))) (by positivity)))
      have hk₄ := pow_le_pow_left₀ hk (maxStep n hi) 4
      have hhist : joint e z n+joint e z (n-1)+(t (n+1)-t n)^4 ≤ P+P := by
        linarith only [h₁,h₂,hk₄,show 0 ≤ τ^4 by positivity]
      have he : A (n+1)=A n+joint e z (n+1)-joint e z n+
          (t (n+1)-t n)*‖J.symm (stageValue cut t e (n+1))‖^2 := by
        unfold A tailEnergy
        rw [Finset.sum_Ioc_succ_top hn,k,Nat.add_sub_cancel]
        ring
      have hu := mul_le_mul_of_nonneg_left hhist (mul_nonneg hL hk)
      change A n ≤ P at prev
      have hnext : A (n+1) ≤ P*(2*L*(t (n+1)-t n)+1) := by
        dsimp only at hstep
        linarith only [he,hu,hstep,prev]
      apply (hnext.trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hp)).trans_eq
      unfold P
      rw [mul_assoc (D*τ^4),← Real.exp_add,show 2*L*t n+2*L*(t (n+1)-t n)=2*L*t (n+1) by ring]
  exact all m (by omega) le_rfl

end CNSAV.Paper
