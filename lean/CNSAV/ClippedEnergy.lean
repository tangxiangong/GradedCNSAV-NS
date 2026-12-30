import CNSAV.DirectEnergy
import CNSAV.DiscreteInitial

/-! The time-weighted regularity test on the actual velocity and SAV.
The positive coefficient of the nodal terms is only needed during
prediction. The stage dissipation is supplied by the joint energy law. -/
namespace CNSAV.Paper
open scoped RealInnerProductSpace BigOperators
open DiscreteInitial

section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The clipped time equals the actual time up to and including cut. -/
noncomputable def clipped (cut : ℕ) (t : ℕ → ℝ) (i : ℕ) := t (min i cut)

/-- Stage representation for all regular steps. The two starting steps
are deliberately excluded from this identity. -/
theorem clipped_stage (t : ℕ → ℝ) (e : ℕ → V) {cut n : ℕ} (hn : 2 ≤ n)
    (hs : 0 < t n) (ht : t n < t (n+1)) :
    let a := clipped cut t n
    let b := clipped cut t (n+1)
    (b+a) • stageValue cut t e (n+1) = b • e (n+1)+a • e n := by
  by_cases h : n < cut
  · simp only [clipped,min_eq_left (show n+1 ≤ cut by omega),min_eq_left h.le,
      regular_stage e hn h hs ht,TimeWeightedEnergy.timeStage,smul_add,smul_smul]
    have hp := add_pos (hs.trans ht) hs
    rw [mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ hp.ne']
  · simp only [clipped,min_eq_right (show cut ≤ n+1 by omega),min_eq_right (le_of_not_gt h),
      stageValue,Nat.add_sub_cancel,velocityWeight,if_neg h,CNSAV.stage]
    module

end

variable {H V E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N cut : ℕ} {t : ℕ → ℝ} {γ : ℝ} {u₀ : V} {J : H ≃L[ℝ] V}
    {B : V →L[ℝ] V →L[ℝ] V} {U P : ℕ → V} {S : ℕ → ℝ}

/-- Right-hand side of the Stokes equation on interval n+1.
The two factors in the load are those of the computed trajectory. -/
noncomputable def velocityForce (B : V →L[ℝ] V →L[ℝ] V) (γ : ℝ)
    (t S : ℕ → ℝ) (U P : ℕ → V) (n : ℕ) :=
  (-(beta γ t n*scalarStage (savWeight n) (S (n+1)) (S n))) • convectionLoad B t U P n

/-- The map L realizes the discrete spatial norm of order p. -/
noncomputable def highEnergy (L : V →ₗ[ℝ] E) (p : ℝ) (cut : ℕ)
    (t : ℕ → ℝ) (U : ℕ → V) (i : ℕ) :=
  (clipped cut t i)^p*‖L (U i)‖^2

/-- Higher velocity norm plus a positive multiple of the joint energy. -/
noncomputable def regularityEnergy (L : V →ₗ[ℝ] E) (p b : ℝ) (cut : ℕ)
    (t S : ℕ → ℝ) (U : ℕ → V) (i : ℕ) :=
  highEnergy L p cut t U i+b*(‖U i‖^2+(S i)^2)

/-- Coefficient of the two nodal norms, including the zero increment
of the clipped weight on the ordinary Crank–Nicolson intervals. -/
noncomputable def nodeGain (q : ℝ) (cut : ℕ) (t : ℕ → ℝ) (n : ℕ) :=
  q^2/4*(clipped cut t (n+1)-clipped cut t n)/clipped cut t (n+1)

private theorem high_gain {s t p q x y : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (hp : 1 ≤ p) (hy : 0 ≤ y) :
    q^2/4*(t-s)/t*(t^p*x+s^p*y) ≤ q^2/4*(t-s)*t^(p-1)*(x+y) := by
  have ht := hs.trans_le hst
  have hm := mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hs.le hst (zero_le_one.trans hp)) hy
  have ha : 0 ≤ q^2/4*(t-s)/t :=
    div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hst)) ht.le
  apply (mul_le_mul_of_nonneg_left (add_le_add le_rfl hm) ha).trans
  rw [Real.rpow_sub_one ht.ne']
  exact le_of_eq (by ring)

/-- High-norm estimate for a prescribed load on any regular interval.
Only the increasing nodes, the first regular index and the clipped ratio
enter the temporal estimate. The order-p norm, its dual load bound and
interpolation are specified by L, F and b. -/
theorem forced_high_step (origin : t 0 = 0) (inc : ∀ i, i < N → t i < t (i+1))
    (starts : 2 ≤ cut) (f : V)
    (L : V →ₗ[ℝ] E) {p q b F : ℝ} {n : ℕ} (lo : 2 ≤ n) (hi : n < N)
    (hp : 1 ≤ p) (hp₁ : p ≤ 3/2) (hq : 0 < q)
    (ratio : q ≤ clipped cut t n/clipped cut t (n+1)) :
    let W := stageValue cut t U (n+1)
    let d := clipped cut t (n+1)
    let D := ⟪L (stokesOperator J W),L W⟫
    let M := highEnergy L p cut t U
    (U (n+1)-U n+(t (n+1)-t n) • stokesOperator J W=(t (n+1)-t n) • f) →
    0 ≤ D →
    (2/q)*d^(p-1)*‖L W‖^2 ≤ q/2*d^p*D+b*‖J.symm W‖^2 →
    |⟪L f,L W⟫| ≤ F*Real.sqrt D →
    M (n+1)-M n+nodeGain q cut t n*(M (n+1)+M n)+
      q/2*(t (n+1)-t n)*d^p*D ≤
      b*stageCost J cut t U n+(t (n+1)-t n)*d^p*F^2 := by
  intro W d D M eq hD interp load
  let a := clipped cut t n
  let k := t (n+1)-t n
  have ht := inc n hi
  have h₀ := inc 0 (by omega)
  rw [origin] at h₀
  have hs := h₀.trans_le (nodes_mono inc (by omega : 1 ≤ n) hi.le)
  have ha : 0 < a := h₀.trans_le (nodes_mono inc (by omega : 1 ≤ min n cut) (by omega))
  have had : a ≤ d := nodes_mono inc (min_le_min (Nat.le_succ n) le_rfl)
    ((min_le_left _ _).trans hi)
  have hk : d-a ≤ k := by
    unfold a d clipped k
    by_cases h : n < cut
    · rw [min_eq_left (show n+1 ≤ cut by omega),min_eq_left h.le]
    · rw [min_eq_right (show cut ≤ n+1 by omega),min_eq_right (le_of_not_gt h)]
      linarith
  have h := DirectEnergy.clipped_forced (stokesOperator J).toLinearMap L
    (U (n+1)) (U n) W _ ha had hk hq ratio hp hp₁ (clipped_stage t U lo hs ht) eq hD
    (b := b) (Fₚ := F) (by simpa only [ContinuousLinearMap.coe_coe,stokesOperator_energy] using interp)
    load
  have gain := high_gain (q := q) (x := ‖L (U (n+1))‖^2) ha had hp (sq_nonneg ‖L (U n)‖)
  change d^p*‖L (U (n+1))‖^2-a^p*‖L (U n)‖^2+
      q^2/4*(d-a)*d^(p-1)*(‖L (U (n+1))‖^2+‖L (U n)‖^2)+q/2*k*d^p*D ≤
      k*(b*⟪stokesOperator J W,W⟫+d^p*F^2) at h
  rw [stokesOperator_energy] at h
  change d^p*‖L (U (n+1))‖^2-a^p*‖L (U n)‖^2+
    q^2/4*(d-a)/d*(d^p*‖L (U (n+1))‖^2+a^p*‖L (U n)‖^2)+q/2*k*d^p*D ≤
    b*(k*‖J.symm W‖^2)+k*d^p*F^2
  linarith only [h,gain]

/-- Direct high-norm test at every regular node, for both stage weights.
D is the square of the stage norm of order p+1. The two remaining
inequalities are spatial interpolation and duality in the order-p test. -/
theorem velocity_high_step (sol : WeightedTrajectory N cut t 1 γ u₀ J B U P S)
    (L : V →ₗ[ℝ] E) {p q b F : ℝ} {n : ℕ} (lo : 2 ≤ n) (hi : n < N)
    (hp : 1 ≤ p) (hp₁ : p ≤ 3/2) (hq : 0 < q)
    (ratio : q ≤ clipped cut t n/clipped cut t (n+1)) :
    let W := stageValue cut t U (n+1)
    let d := clipped cut t (n+1)
    let D := ⟪L (stokesOperator J W),L W⟫
    let M := highEnergy L p cut t U
    0 ≤ D →
    (2/q)*d^(p-1)*‖L W‖^2 ≤ q/2*d^p*D+b*‖J.symm W‖^2 →
    |⟪L (velocityForce B γ t S U P n),L W⟫| ≤ F*Real.sqrt D →
    M (n+1)-M n+nodeGain q cut t n*(M (n+1)+M n)+
      q/2*(t (n+1)-t n)*d^p*D ≤
      b*stageCost J cut t U n+(t (n+1)-t n)*d^p*F^2 := by
  intro W d D M hD interp load
  let k := t (n+1)-t n
  have eq : U (n+1)-U n+k • stokesOperator J W=k • velocityForce B γ t S U P n := by
    have h := (sol.advance n hi).momentum
    simp only [mul_one,ContinuousLinearMap.coe_coe] at h
    simp only [W,k,stageValue,Nat.add_sub_cancel,velocityForce,neg_smul,smul_neg,
      smul_smul,← mul_assoc]
    exact eq_neg_of_add_eq_zero_left h
  exact forced_high_step (U := U) (J := J) sol.origin sol.inc sol.starts
    (velocityForce B γ t S U P n) L lo hi hp hp₁ hq ratio eq hD interp load

private theorem absorb_new_node {x y z d w : ℝ} (hw : 0 ≤ w) (hs : w ≤ 1/2)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hd : 0 ≤ d)
    (step : x-y+d ≤ w*(x+y+z)) :
    x+d ≤ y+4*w*(y+z) := by
  have hh := mul_nonneg (show 0 ≤ 1-2*w by linarith only [hs])
    (mul_nonneg hw (add_nonneg hy hz))
  apply le_of_mul_le_mul_left _ (show 0 < 1-w by linarith only [hs])
  linarith only [step,hh,mul_nonneg hw hz,mul_nonneg hw hd]

/-- The continuation inequality follows from spatial estimates on the
current stage and the known extrapolation. The mass test is supplied
by the joint energy law, including its scalar component. No estimate
of any future unknown enters the argument. -/
theorem regularity_step (sol : WeightedTrajectory N cut t 1 γ u₀ J B U P S)
    (L : V →ₗ[ℝ] E) {p q b F R : ℝ} {n : ℕ} (lo : 2 ≤ n) (hi : n < N)
    (hγ : 0 ≤ γ) (hp : 1 ≤ p) (hp₁ : p ≤ 3/2) (hq : 0 < q)
    (hb : 0 ≤ b) (hR : 0 ≤ R) (small : R*(t (n+1)-t n) ≤ 1/2)
    (ratio : q ≤ clipped cut t n/clipped cut t (n+1)) :
    let W := stageValue cut t U (n+1)
    let d := clipped cut t (n+1)
    let D := ⟪L (stokesOperator J W),L W⟫
    let M := highEnergy L p cut t U
    let Eᵢ := regularityEnergy L p b cut t S U
    0 ≤ D →
    (2/q)*d^(p-1)*‖L W‖^2 ≤ q/2*d^p*D+b*‖J.symm W‖^2 →
    |⟪L (velocityForce B γ t S U P n),L W⟫| ≤ F*Real.sqrt D →
    d^p*F^2 ≤ R*(M (n+1)+M n+M (n-1)) →
    Eᵢ (n+1)+b*stageCost J cut t U n ≤
      Eᵢ n+4*R*(t (n+1)-t n)*(Eᵢ n+Eᵢ (n-1)) := by
  intro W d D M Eᵢ hD interp pairing load
  have high := velocity_high_step sol L lo hi hp hp₁ hq ratio hD
    (b := b) (F := F) interp pairing
  have hk := sub_nonneg.mpr (sol.inc n hi).le
  have hd (i : ℕ) (h : i ≤ N) : 0 ≤ clipped cut t i :=
    sol.time_nonneg ((min_le_left _ _).trans h)
  have hM (i : ℕ) (h : i ≤ N) : 0 ≤ M i :=
    mul_nonneg (Real.rpow_nonneg (hd i h) p) (sq_nonneg _)
  have hE (i : ℕ) : M i ≤ Eᵢ i :=
    le_add_of_nonneg_right (mul_nonneg hb (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hcost : 0 ≤ stageCost J cut t U n := mul_nonneg hk (sq_nonneg _)
  have hinc : 0 ≤ clipped cut t (n+1)-clipped cut t n :=
    sub_nonneg.mpr (nodes_mono sol.inc (min_le_min (Nat.le_succ n) le_rfl)
      ((min_le_left _ _).trans hi))
  have gain : 0 ≤ nodeGain q cut t n*(M (n+1)+M n) :=
    mul_nonneg (div_nonneg (mul_nonneg (by positivity) hinc) (hd _ hi))
      (add_nonneg (hM _ hi) (hM _ hi.le))
  have extra : 0 ≤ q/2*(t (n+1)-t n)*d^p*D :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hk)
      (Real.rpow_nonneg (hd _ hi) p)) hD
  have hforce := mul_le_mul_of_nonneg_left (load.trans
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hE _) (hE _)) (hE _)) hR)) hk
  have low : ‖U (n+1)‖^2+(S (n+1))^2+2*stageCost J cut t U n ≤ ‖U n‖^2+(S n)^2 := by
    have now := sol.energy_sum hi
    rw [Finset.sum_range_succ] at now
    linarith only [now,sol.energy_sum hi.le,stage_cost_le sol hγ hi]
  have joint : Eᵢ (n+1)-Eᵢ n+2*b*stageCost J cut t U n ≤ M (n+1)-M n := by
    unfold Eᵢ regularityEnergy M
    linarith only [mul_le_mul_of_nonneg_left low hb]
  rw [show 4*R*(t (n+1)-t n)=4*(R*(t (n+1)-t n)) by ring]
  apply absorb_new_node (mul_nonneg hR hk) small ((hM _ hi.le).trans (hE _))
    ((hM _ (by omega)).trans (hE _)) (mul_nonneg hb hcost)
  change M (n+1)-M n+nodeGain q cut t n*(M (n+1)+M n)+
      q/2*(t (n+1)-t n)*d^p*D ≤
      b*stageCost J cut t U n+(t (n+1)-t n)*d^p*F^2 at high
  linarith only [joint,high,gain,extra,hforce]

/-- Clipping an increasing mesh starting at zero after at least two steps
preserves the original lower node ratio at every regular index. -/
theorem clipped_ratio {τ α : ℝ} (g : Grid N t τ α)
    (origin : t 0 = 0) (inc : ∀ i, i < N+2 → t i < t (i+1)) (starts : 2 ≤ cut)
    {n : ℕ} (lo : 2 ≤ n) (hi : n < N+2) :
    1/g.nodeRatio ≤ clipped cut t n/clipped cut t (n+1) := by
  have hq := zero_lt_one.trans_le g.nodeRatio_pos
  have h₀ := inc 0 (by omega)
  rw [origin] at h₀
  have ht : 0 < clipped cut t (n+1) := h₀.trans_le
    (nodes_mono inc (by omega : 1 ≤ min (n+1) cut) (by omega))
  rw [div_le_div_iff₀ hq ht,one_mul,mul_comm _ g.nodeRatio]
  by_cases h : n < cut
  · obtain ⟨j,rfl⟩ : ∃ j, n=j+2 := ⟨n-2,by omega⟩
    simp only [clipped,min_eq_left (show j+2+1 ≤ cut by omega),min_eq_left h.le]
    exact (g.adjacentNodes j (by omega)).1
  · simp only [clipped,min_eq_right (show cut ≤ n+1 by omega),
      min_eq_right (le_of_not_gt h)] at ht ⊢
    exact le_mul_of_one_le_left ht.le g.nodeRatio_pos

/-- Nonnegativity of the joint higher energy at an actual time level. -/
theorem regularity_nonneg (sol : WeightedTrajectory N cut t 1 γ u₀ J B U P S)
    (L : V →ₗ[ℝ] E) (p : ℝ) {b : ℝ} (hb : 0 ≤ b) {i : ℕ} (hi : i ≤ N) :
    0 ≤ regularityEnergy L p b cut t S U i := by
  have ht : 0 ≤ clipped cut t i := sol.time_nonneg ((min_le_left _ _).trans hi)
  unfold regularityEnergy highEnergy
  positivity

end CNSAV.Paper
