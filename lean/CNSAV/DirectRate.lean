import CNSAV.DirectStokes
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Adjoint summation of shifted Stokes errors on a graded grid. Local
defect and semigroup smoothing bounds are analytic inputs. -/
namespace CNSAV.DirectRate

open scoped BigOperators RealInnerProductSpace

/-- The grading condition and the two weighted square sums bound the sum
of regular defect pairings. The exponent is `β = 2-2α`. -/
theorem regular_pairing_sum (N : ℕ) (t k a b defect : ℕ → ℝ)
    {α τ G C C₁ C₂ av bz : ℝ}
    (hC : 0 ≤ C)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hav : 0 ≤ av) (hbz : 0 ≤ bz)
    (ht : ∀ i < N, 0 < t i) (hk : ∀ i < N, 0 ≤ k i)
    (ha : ∀ i < N, 0 ≤ a i) (hb : ∀ i < N, 0 ≤ b i)
    (grading : ∀ i < N, k i ≤ G*τ*(t i)^α)
    (local_defect : ∀ i < N, |defect i| ≤ C*(k i)^3/(t i)*a i*b i)
    (smooth_a : (∑ i ∈ Finset.range N, k i*(t i)^(1-2*(2-2*α))*(a i)^2) ≤ C₁*av^2)
    (smooth_b : (∑ i ∈ Finset.range N, k i*t i*(b i)^2) ≤ C₂*bz^2) :
    (∑ i ∈ Finset.range N, |defect i|) ≤
      (C*G^2*Real.sqrt C₁*Real.sqrt C₂)*τ^2*av*bz := by
  let β := 2-2*α
  let p i := k i*(t i)^(1-2*β)*(a i)^2
  let q i := k i*t i*(b i)^2
  let r i := k i*(t i)^(1-β)*a i*b i
  have hpn i (hi : i ∈ Finset.range N) : 0 ≤ p i := by
    have hk' := hk i (Finset.mem_range.mp hi)
    have ht' := (ht i (Finset.mem_range.mp hi)).le
    dsimp only [p]
    positivity
  have hqn i (hi : i ∈ Finset.range N) : 0 ≤ q i := by
    have hk' := hk i (Finset.mem_range.mp hi)
    have ht' := (ht i (Finset.mem_range.mp hi)).le
    dsimp only [q]
    positivity
  have hrn i (hi : i ∈ Finset.range N) : 0 ≤ r i := by
    have hh := Finset.mem_range.mp hi
    have h₀ := hk i hh
    have h₁ := (ht i hh).le
    have h₂ := ha i hh
    have h₃ := hb i hh
    dsimp only [r]
    positivity
  have hh i (hi : i ∈ Finset.range N) : (r i)^2 = p i*q i := by
    have hti := ht i (Finset.mem_range.mp hi)
    have power : ((t i)^(1-β))^2 = (t i)^(1-2*β)*t i := by
      rw [← Real.rpow_mul_natCast hti.le,
        show (1-β)*(2:ℕ) = (1-2*β)+1 by norm_num; ring,
        Real.rpow_add hti,Real.rpow_one]
    dsimp only [r,p,q]
    simp only [mul_pow,power]
    ring
  have hCS := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul (Finset.range N) hpn hqn hh
  have hs : (∑ i ∈ Finset.range N, r i) ≤ Real.sqrt C₁*Real.sqrt C₂*av*bz := by
    have hu : (∑ i ∈ Finset.range N, p i) ≤ C₁*av^2 := smooth_a
    have hv : (∑ i ∈ Finset.range N, q i) ≤ C₂*bz^2 := smooth_b
    have h := mul_le_mul hu hv (Finset.sum_nonneg hqn) (by positivity)
    apply (sq_le_sq₀ (Finset.sum_nonneg hrn) (by positivity)).mp
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hC₁,Real.sq_sqrt hC₂]
    exact (hCS.trans h).trans_eq (by ring)
  have hcost i (hi : i ∈ Finset.range N) : |defect i| ≤ (C*G^2*τ^2)*r i := by
    have h := Finset.mem_range.mp hi
    have hti : 0 < t i := ht i h
    have hki : 0 ≤ k i := hk i h
    have hai : 0 ≤ a i := ha i h
    have hbi : 0 ≤ b i := hb i h
    have square := pow_le_pow_left₀ hki (grading i h) 2
    have powers : ((t i)^α)^2/(t i) = (t i)^(1-β) := by
      rw [← Real.rpow_mul_natCast hti.le,← Real.rpow_sub_one hti.ne']
      congr 1
      dsimp only [β]
      norm_num
      ring
    have small : (k i)^2/(t i) ≤ G^2*τ^2*(t i)^(1-β) := by
      have sq := div_le_div_of_nonneg_right square hti.le
      rw [mul_pow,mul_pow,mul_div_assoc,powers] at sq
      exact sq
    calc
      _ ≤ C*(k i)^3/(t i)*a i*b i := local_defect i h
      _ = (C*k i*a i*b i)*((k i)^2/(t i)) := by ring
      _ ≤ (C*k i*a i*b i)*(G^2*τ^2*(t i)^(1-β)) :=
        mul_le_mul_of_nonneg_left small (by positivity)
      _ = _ := by dsimp only [r]; ring
  calc
    _ ≤ ∑ i ∈ Finset.range N, (C*G^2*τ^2)*r i := Finset.sum_le_sum hcost
    _ ≤ (C*G^2*τ^2)*(Real.sqrt C₁*Real.sqrt C₂*av*bz) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

section Hilbert

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The step map between the two shifted endpoint coordinates. -/
noncomputable def conjugateStep (B : ℕ → V ≃L[ℝ] V) (R : ℕ → V →L[ℝ] V) (i : ℕ) :
    V →L[ℝ] V :=
  (B (i+1)).toContinuousLinearMap.comp ((R i).comp (B i).symm.toContinuousLinearMap)

omit [CompleteSpace V] in
/-- A homogeneous weighted or backward Euler Stokes step contracts between
the shifted endpoint coordinates. -/
theorem conjugateStep_contract (A : V →ₗ[ℝ] V)
    (symm : ∀ u v, ⟪A u,v⟫ = ⟪u,A v⟫) (pos : ∀ u, 0 ≤ ⟪A u,u⟫)
    (t : ℕ → ℝ) (B : ℕ → V ≃L[ℝ] V) (R : ℕ → V →L[ℝ] V) (i : ℕ)
    (hs : 0 ≤ t i) (ht : t i < t (i+1))
    (shift : ∀ j v, B j v = DirectStokes.shifted A (t j) v)
    (advance : ∀ v, R i v-v+(t (i+1)-t i) •
      A (stage (weightedTheta t i) (R i v) v) = 0) (z : V) :
    ‖conjugateStep B R i z‖ ≤ ‖z‖ := by
  let v := (B i).symm z
  have hz : B i v = z := (B i).apply_symm_apply z
  change ‖B (i+1) (R i v)‖ ≤ _
  rw [← hz,shift,shift]
  have h := advance v
  by_cases init : i < 2
  · simp only [weightedTheta,if_pos init,stage,one_smul,sub_self,zero_smul,add_zero] at h
    exact DirectStokes.euler_contraction A symm pos hs ht _ _ h
  · simp only [weightedTheta,if_neg init] at h
    exact DirectStokes.regular_contraction A symm pos hs ht _ _ h

omit [CompleteSpace V] in
/-- The homogeneous step commutes with the Stokes operator. Apply the
operator to the step equation and use coercivity to identify the two
resulting solutions. -/
theorem stokes_step_commutes (A : V →ₗ[ℝ] V) (pos : ∀ v, 0 ≤ ⟪A v,v⟫)
    (R : V →L[ℝ] V) {θ k : ℝ} (hc : 0 ≤ θ*k)
    (advance : ∀ v, R v-v+k • A (stage θ (R v) v) = 0) :
    Function.Commute R A := by
  intro v
  have balance (w : V) : DirectStokes.shifted A (θ*k) (R w) = w-((1-θ)*k) • A w := by
    apply eq_of_sub_eq_zero
    calc
      _ = R w-w+k • A (stage θ (R w) w) := by
        simp only [DirectStokes.shifted,stage,map_add,map_smul]
        module
      _ = 0 := advance w
  have aux : DirectStokes.shifted A (θ*k) (A (R v)) = A v-((1-θ)*k) • A (A v) := by
    have h := congrArg A (balance v)
    simpa only [DirectStokes.shifted,map_add,map_sub,map_smul] using h
  let w := R (A v)-A (R v)
  have hz : w+(θ*k) • A w = 0 := by
    calc
      _ = DirectStokes.shifted A (θ*k) (R (A v))-DirectStokes.shifted A (θ*k) (A (R v)) := by
        simp only [w,DirectStokes.shifted,map_sub]
        module
      _ = 0 := sub_eq_zero.mpr ((balance (A v)).trans aux.symm)
  have h := congrArg (fun x : V => ⟪x,w⟫) hz
  change ⟪w+(θ*k) • A w,w⟫ = ⟪0,w⟫ at h
  rw [inner_add_left,real_inner_self_eq_norm_sq,real_inner_smul_left,inner_zero_left] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith only [h,mul_nonneg hc (pos w),norm_nonneg w]))

omit [CompleteSpace V] in
/-- Commutation with the Stokes operator implies commutation with the
final shift at any time. -/
theorem commute_with_shift (A : V →ₗ[ℝ] V) (R : V →L[ℝ] V) (T : ℝ)
    (h : Function.Commute R A) : Function.Commute R (DirectStokes.shifted A T) := by
  intro v
  change R (v+T • A v) = R v+T • A (R v)
  rw [map_add,map_smul,h v]

/-- The adjoint of a mass contraction is itself a mass contraction. -/
theorem adjoint_contract (R : V →L[ℝ] V) (contract : ∀ v, ‖R v‖ ≤ ‖v‖) (z : V) :
    ‖R.adjoint z‖ ≤ ‖z‖ := by
  let q := R.adjoint z
  change ‖q‖ ≤ ‖z‖
  by_cases hq : q = 0
  · rw [hq,norm_zero]; exact norm_nonneg z
  have h : ‖q‖*‖q‖ ≤ ‖z‖*‖q‖ := by
    calc
      _ = ⟪q,q⟫ := by rw [real_inner_self_eq_norm_sq,pow_two]
      _ = ⟪z,R q⟫ := R.adjoint_inner_left q z
      _ ≤ ‖z‖*‖R q‖ := real_inner_le_norm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (contract q) (norm_nonneg _)
  exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hq)

/-- Pull a final test at node `m` back to node `i` by the adjoints of
the intervening step maps. -/
noncomputable def backwardTest (L : ℕ → V →L[ℝ] V) (m : ℕ) (z : V) (i : ℕ) : V :=
  Nat.rec z (fun r w => (L (m-(r+1))).adjoint w) (m-i)

/-- The final backward test has no intervening factors. -/
@[simp] theorem backwardTest_final (L : ℕ → V →L[ℝ] V) (m : ℕ) (z : V) :
    backwardTest L m z m = z := by
  simp only [backwardTest,Nat.sub_self,Nat.rec_zero]

/-- The test at node `i` is the adjoint of step `i` applied to the
test at node `i+1`. -/
theorem backwardTest_step (L : ℕ → V →L[ℝ] V) (m : ℕ) (z : V) {i : ℕ} (hi : i < m) :
    backwardTest L m z i = (L i).adjoint (backwardTest L m z (i+1)) := by
  let r := m-(i+1)
  have hr : m-i = r+1 := by dsimp only [r]; omega
  have hi' : m-(r+1) = i := by omega
  unfold backwardTest
  change Nat.rec z (fun r w => (L (m-(r+1))).adjoint w) (m-i) =
    (L i).adjoint (Nat.rec z (fun r w => (L (m-(r+1))).adjoint w) r)
  rw [hr]
  change (L (m-(r+1))).adjoint
    (Nat.rec z (fun r w => (L (m-(r+1))).adjoint w) r) = _
  rw [hi']

/-- All backward tests have mass bounded by the final test mass. -/
theorem backwardTest_norm (L : ℕ → V →L[ℝ] V) (m : ℕ) (z : V)
    (contract : ∀ i < m, ∀ v, ‖L i v‖ ≤ ‖v‖) (i : ℕ) :
    ‖backwardTest L m z i‖ ≤ ‖z‖ := by
  let W (r : ℕ) : V := Nat.rec z (fun r w => (L (m-(r+1))).adjoint w) r
  have hnorm (r : ℕ) (hr : r ≤ m) : ‖W r‖ ≤ ‖z‖ := by
    induction r with
    | zero => exact le_rfl
    | succ r ih =>
      have hm : m-(r+1) < m := by omega
      change ‖(L (m-(r+1))).adjoint (W r)‖ ≤ _
      exact (adjoint_contract _ (contract _ hm) _).trans (ih (by omega))
  exact hnorm (m-i) (Nat.sub_le _ _)

/-- Pair the shifted error recurrence with its backward tests. The step
maps cancel and each shifted defect acts against the test at its output
node. -/
theorem shifted_error_pairing (L : ℕ → V →L[ℝ] V) (err d : ℕ → V) (m : ℕ) (z : V)
    (step : ∀ i < m, err (i+1) = L i (err i)+d i) :
    ⟪err m,z⟫ - ⟪err 0,backwardTest L m z 0⟫ =
      ∑ i ∈ Finset.range m, ⟪d i,backwardTest L m z (i+1)⟫ := by
  let pairing (i : ℕ) := ⟪err i,backwardTest L m z i⟫
  have hd (i : ℕ) (hi : i ∈ Finset.range m) :
      pairing (i+1)-pairing i = ⟪d i,backwardTest L m z (i+1)⟫ := by
    have h := Finset.mem_range.mp hi
    dsimp only [pairing]
    rw [step i h, inner_add_left, ← ContinuousLinearMap.adjoint_inner_right,
      ← backwardTest_step L m z h, add_sub_cancel_left]
  have final : pairing m = ⟪err m,z⟫ := by simp only [pairing,backwardTest_final]
  rw [← final]
  change pairing m-pairing 0 = _
  rw [← Finset.sum_range_sub pairing]
  exact Finset.sum_congr rfl hd

omit [CompleteSpace V] in
/-- Subtract the exact trajectory from the discrete update and shift both
sides. The resulting recurrence uses the conjugated step map. -/
theorem shifted_recurrence (B : ℕ → V ≃L[ℝ] V) (R : ℕ → V →L[ℝ] V)
    (u exactValue : ℕ → V) (i : ℕ) (advance : u (i+1) = R i (u i)) :
    B (i+1) (u (i+1)-exactValue (i+1)) =
      conjugateStep B R i (B i (u i-exactValue i))+
      B (i+1) (R i (exactValue i)-exactValue (i+1)) := by
  simp only [conjugateStep,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]
  rw [advance, ← map_add]
  congr 1
  simp only [map_sub]
  abel

/-- Two startup pairing bounds and the regular pairing and smoothing
bounds imply second order for the shifted error in the mass norm.
The error and defect arrays can be supplied by `shifted_recurrence`.
The analytic bounds use the actual adjoint test at each output node. -/
theorem shifted_error_rate (L : ℕ → V →L[ℝ] V) (err d : ℕ → V) (N : ℕ)
    (t k a : ℕ → ℝ) (b : V → ℕ → ℝ)
    {α τ G C₀ C C₁ C₂ av : ℝ}
    (hC₀ : 0 ≤ C₀) (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hav : 0 ≤ av)
    (zero : err 0 = 0)
    (step : ∀ i < N+2, err (i+1) = L i (err i)+d i)
    (ht : ∀ i < N, 0 < t i) (hk : ∀ i < N, 0 ≤ k i)
    (ha : ∀ i < N, 0 ≤ a i) (hb : ∀ z i, i < N → 0 ≤ b z i)
    (grading : ∀ i < N, k i ≤ G*τ*(t i)^α)
    (startup : ∀ z i, i < 2 →
      |⟪d i,backwardTest L (N+2) z (i+1)⟫| ≤ C₀*τ^2*av*‖z‖)
    (regular : ∀ z i, i < N →
      |⟪d (i+2),backwardTest L (N+2) z (i+3)⟫| ≤ C*(k i)^3/(t i)*a i*b z i)
    (smooth_a : (∑ i ∈ Finset.range N, k i*(t i)^(1-2*(2-2*α))*(a i)^2) ≤ C₁*av^2)
    (smooth_b : ∀ z, (∑ i ∈ Finset.range N, k i*t i*(b z i)^2) ≤ C₂*‖z‖^2) :
    ‖err (N+2)‖ ≤ (2*C₀+C*G^2*Real.sqrt C₁*Real.sqrt C₂)*τ^2*av := by
  have dual (z : V) : |⟪err (N+2),z⟫| ≤
      (2*C₀+C*G^2*Real.sqrt C₁*Real.sqrt C₂)*τ^2*av*‖z‖ := by
    let f i := ⟪d i,backwardTest L (N+2) z (i+1)⟫
    have hp := shifted_error_pairing L err d (N+2) z step
    rw [zero, inner_zero_left,sub_zero] at hp
    change ⟪err (N+2),z⟫ = ∑ i ∈ Finset.range (N+2), f i at hp
    have hs₀ : |f 0| ≤ C₀*τ^2*av*‖z‖ := startup z 0 (by decide)
    have hs₁ : |f 1| ≤ C₀*τ^2*av*‖z‖ := startup z 1 (by decide)
    have hsum : (∑ i ∈ Finset.range (N+2), |f i|) =
        |f 0|+|f 1|+∑ i ∈ Finset.range N, |f (i+2)| := by
      rw [show N+2=2+N by omega,Finset.sum_range_add]
      simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.add_comm 2]
    have hreg := regular_pairing_sum N t k a (b z) (fun i => f (i+2))
      hC hC₁ hC₂ hav (norm_nonneg z) ht hk ha (hb z) grading (regular z) smooth_a (smooth_b z)
    rw [hp]
    calc
      _ ≤ ∑ i ∈ Finset.range (N+2), |f i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := by rw [hsum]; nlinarith only [hs₀,hs₁,hreg]
  let z := err (N+2)
  change ‖z‖ ≤ _
  by_cases hz : z = 0
  · rw [hz,norm_zero]
    positivity
  · have h := dual z
    change |⟪z,z⟫| ≤ _ at h
    rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _),pow_two] at h
    exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hz)

omit [CompleteSpace V] in
/-- If the error map commutes with the last shift, the shifted estimate
can be applied to the inverse-shifted datum. A bound on its initial
regularity then gives the mass estimate. -/
theorem unshift_error_rate (B : V ≃L[ℝ] V) (err : V → V) (regularity : V → ℝ)
    {C K τ β t : ℝ} (hC : 0 ≤ C)
    (commute : ∀ v, B (err v) = err (B v))
    (rate : ∀ v, ‖B (err v)‖ ≤ C*τ^2*regularity v)
    (smooth : ∀ v, regularity (B.symm v) ≤ K*t^(-β)*‖v‖) (v : V) :
    ‖err v‖ ≤ (C*K)*τ^2*t^(-β)*‖v‖ := by
  have h := rate (B.symm v)
  rw [commute,B.apply_symm_apply] at h
  exact (h.trans (mul_le_mul_of_nonneg_left (smooth v) (by positivity))).trans_eq (by ring)

end Hilbert
end CNSAV.DirectRate
