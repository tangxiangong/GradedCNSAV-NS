import CNSAV.PaperData
import CNSAV.Solvability

/-! The initial dissipation is estimated on the SAV trajectory itself.
The smooth comparison only enters through its projection error and
the two momentum pairings. The high test needs smallness at old nodes. -/
namespace CNSAV.DiscreteInitial
open scoped RealInnerProductSpace BigOperators
open Paper

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {N cut : ℕ} {t : ℕ → ℝ} {τ α γ : ℝ}
    {u₀ : V} {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {U P : ℕ → V} {S : ℕ → ℝ}

/-- The actual stage dissipation on the interval ending at node n+1. -/
noncomputable def stageCost (J : H ≃L[ℝ] V) (cut : ℕ) (t : ℕ → ℝ) (U : ℕ → V) (n : ℕ) :=
  (t (n+1)-t n)*‖J.symm (stageValue cut t U (n+1))‖^2

/-- Retain the velocity dissipation and discard only nonnegative terms
in the energy identity. The velocity and scalar weights can differ. -/
theorem stage_cost_le (sol : WeightedTrajectory N cut t 1 γ u₀ J B U P S)
    (hγ : 0 ≤ γ) {n : ℕ} (hn : n < N) :
    2*stageCost J cut t U n ≤ spentEnergy J 1 γ cut t U S n := by
  have hk := sub_nonneg.mpr (sol.inc n hn).le
  obtain ⟨hθ,hϑ⟩ := weights_bounds cut (sol.time_nonneg hn.le) (sol.inc n hn)
  have hu := mul_nonneg (show 0 ≤ 2*velocityWeight cut t n-1 by linarith [hθ.1])
    (sq_nonneg ‖U (n+1)-U n‖)
  have hs := mul_nonneg (show 0 ≤ 2*savWeight n-1 by linarith [hϑ.1])
    (sq_nonneg (S (n+1)-S n))
  have hd := mul_nonneg hk (mul_nonneg hγ (sq_nonneg (scalarStage (savWeight n) (S (n+1)) (S n))))
  simp only [stageCost,stageValue,Nat.add_sub_cancel,spentEnergy]
  linarith only [hu,hs,hd]

/-- Smooth momentum pairing on each interval. Bounds on the Stokes
image and gradient of z give a constant independent of both meshes. -/
noncomputable def smoothTest (J : H ≃L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] V)
    (cut : ℕ) (γ : ℝ) (t S : ℕ → ℝ) (U P : ℕ → V) (z : V) (n : ℕ) :=
  ⟪stageValue cut t U (n+1),stokesOperator J z⟫+
  beta γ t n*scalarStage (savWeight n) (S (n+1)) (S n)*⟪convectionLoad B t U P n,z⟫

/-- Sum the momentum equation against a fixed spatial test function. -/
theorem smooth_test_sum (sol : WeightedTrajectory N cut t 1 γ u₀ J B U P S)
    (z : V) {C : ℝ} {m : ℕ} (hm : m ≤ N)
    (tests : ∀ n < m, smoothTest J B cut γ t S U P z n ≤ C) :
    ⟪u₀-U m,z⟫ ≤ C*t m := by
  induction m with
  | zero => simp [sol.initial,sol.origin]
  | succ m ih =>
    have prev := ih (by omega) (fun n hn => tests n (by omega))
    have h := (sol.advance m hm).test z
    simp only [ContinuousLinearMap.coe_coe,mul_one,stokesOperator_symmetric J _ z] at h
    have hx := mul_le_mul_of_nonneg_left (tests m (by omega)) (sub_nonneg.mpr (sol.inc m hm).le)
    simp only [smoothTest,stageValue,Nat.add_sub_cancel] at hx
    rw [inner_sub_left] at h prev ⊢
    linarith only [prev,h,hx]

/-- The exponential scalar estimate controls the energy transferred from
the scalar up to a predicted node, including the two Euler starts. -/
theorem scalar_energy_loss [FiniteDimensional ℝ V] (g : Grid N t τ α)
    (sol : WeightedTrajectory (N+2) cut t 1 γ u₀ J B U P S)
    (hγ : 0 ≤ γ) (hT : γ*t (N+2) ≤ 1) {m : ℕ} (hm : m ≤ cut) :
    1-(S m)^2 ≤ 2*(γ+scalarConstant g γ u₀*t (N+2))*t m := by
  cases m with
  | zero => simp [sol.origin,sol.scalarInitial]
  | succ n =>
    have hi := hm.trans sol.last
    have herr := scalar_early g sol hγ hT hm
    have he := (neg_le_abs (SAV.error γ t S (n+1))).trans
      ((le_add_of_nonneg_right (abs_nonneg _)).trans herr)
    simp only [SAV.error,exactSAV] at he
    have hk := sub_nonneg.mpr (sol.inc n hi).le
    have hl := sol.time_nonneg (Nat.le_of_succ_le hi)
    have hq : (t (n+1)-t n)^2 ≤ t (N+2)*t (n+1) := by
      rw [sq]
      exact mul_le_mul ((sub_le_self _ hl).trans (nodes_mono sol.inc hi le_rfl))
        (sub_le_self _ hl) hk (sol.time_nonneg le_rfl)
    linarith only [he,Real.add_one_le_exp (-γ*t (n+1)),sq_nonneg (1-S (n+1)),
      mul_le_mul_of_nonneg_left hq (scalarConstant_nonneg g γ u₀)]

/-- Joint energy compared with a smooth projected datum. The right
side involves its mass approximation error and a multiple of elapsed
time, with no inverse estimate on the initial velocity. -/
theorem comparison [FiniteDimensional ℝ V] (g : Grid N t τ α)
    (sol : WeightedTrajectory (N+2) cut t 1 γ u₀ J B U P S)
    (hγ : 0 ≤ γ) (hT : γ*t (N+2) ≤ 1) {m : ℕ} (hm : m ≤ cut)
    (z : V) {ρ C : ℝ} (approx : ‖u₀-z‖ ≤ ρ)
    (tests : ∀ n < m, smoothTest J B cut γ t S U P z n ≤ C) :
    ‖U m-z‖^2+2*(∑ n ∈ Finset.range m, stageCost J cut t U n) ≤
      ρ^2+2*(C+γ+scalarConstant g γ u₀*t (N+2))*t m := by
  have hi := hm.trans sol.last
  have hsum := Finset.sum_le_sum (s := Finset.range m)
    (fun n hn => stage_cost_le sol hγ ((Finset.mem_range.mp hn).trans_le hi))
  rw [← Finset.mul_sum] at hsum
  have ht := smooth_test_sum sol z hi tests
  have he := scalar_energy_loss g sol hγ hT hm
  have ha := pow_le_pow_left₀ (norm_nonneg _) approx 2
  rw [inner_sub_left] at ht
  rw [norm_sub_sq_real] at ha ⊢
  linarith only [sol.energy_sum hi,hsum,ht,he,ha]

/-- Half of the positive nodal term suffices to absorb the current
unknown. The small coefficient is determined before computing this node. -/
theorem absorb_current {c r x y C D Y : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (small : C*Y ≤ c/2) (test : y-x+c*r*(y+x) ≤ C*D+C*Y*r*(y+x)) :
    y+c/2*r*(y+x) ≤ x+C*D := by
  linarith only [test,mul_le_mul_of_nonneg_right small (mul_nonneg hr (add_nonneg hy hx))]

/-- Tolerance depending only on the order, history and test coefficients
and the desired size of the strong norm. -/
noncomputable def localTolerance (p K C c ε : ℝ) :=
  (min (ε^2) (c/(2*C))/K)^p

/-- Choose a tolerance before the grid. The returned bound uses the
explicit localTolerance, common to every realization of the coefficients. M is the weighted nodal high norm
squared, Y the squared weighted strong norm of the extrapolation, and D
the stage dissipation. The first two times and the dissipation enter through
the budget supplied by the comparison estimate. The regular sum starts at
the interval ending at node 3. -/
theorem uniform_local_bounds {p K C c ε : ℝ} (hp : 0 < p) (hK : 0 < K)
    (hC : 0 < C) (hc : 0 < c) (hε : 0 < ε) :
    let δ := localTolerance p K C c ε
    0 < δ ∧ ∀ (N : ℕ) (M Y D r : ℕ → ℝ),
      (∀ i, 1 ≤ i → i ≤ N+2 → 0 ≤ M i) →
      (∀ j < N, 0 ≤ r (j+3)) →
      M 1 ≤ δ →
      (∀ m ≤ N, M 2+C*(∑ j ∈ Finset.range m, D (j+3)) ≤ δ) →
      (∀ i, 1 ≤ i → i ≤ N+1 → (∀ l, 1 ≤ l → l ≤ i → M l ≤ δ) →
        Y (i+1) ≤ K*δ^(1/p)) →
      (∀ j < N, M (j+3)-M (j+2)+c*r (j+3)*(M (j+3)+M (j+2)) ≤
        C*D (j+3)+C*Y (j+3)*r (j+3)*(M (j+3)+M (j+2))) →
      (∀ i, 1 ≤ i → i ≤ N+2 → M i ≤ δ) ∧
      (∀ i, 2 ≤ i → i ≤ N+2 → Y i ≤ ε^2) ∧
      (∀ m ≤ N, M (m+2)+
        ∑ j ∈ Finset.range m, c/2*r (j+3)*(M (j+3)+M (j+2)) ≤ δ) := by
  let a := min (ε^2) (c/(2*C))
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  let δ := (a/K)^p
  have hd : 0 < δ := by unfold δ; positivity
  have he : K*δ^(1/p)=a := by
    unfold δ
    rw [← Real.rpow_mul (div_pos ha hK).le,mul_one_div_cancel hp.ne',Real.rpow_one,
      mul_div_cancel₀ _ hK.ne']
  have hsmall : C*a ≤ c/2 := by
    have h := (le_div_iff₀ (show 0 < 2*C by positivity)).mp
      (show a ≤ c/(2*C) from min_le_right _ _)
    linarith only [h]
  refine ⟨hd,?_⟩
  intro N M Y D r nonneg ratio first budget history test
  let cost := fun j => c/2*r (j+3)*(M (j+3)+M (j+2))
  have cost_pos (j : ℕ) (hj : j < N) : 0 ≤ cost j :=
    mul_nonneg (mul_nonneg (by positivity) (ratio j hj))
      (add_nonneg (nonneg _ (by omega) (by omega)) (nonneg _ (by omega) (by omega)))
  have step (j : ℕ) (hj : j < N) (old : ∀ l, 1 ≤ l → l ≤ j+2 → M l ≤ δ) :
      M (j+3)+cost j ≤ M (j+2)+C*D (j+3) := by
    have hy := (history (j+2) (by omega) (by omega) old).trans_eq he
    exact absorb_current (ratio j hj) (nonneg _ (by omega) (by omega))
      (nonneg _ (by omega) (by omega))
      ((mul_le_mul_of_nonneg_left hy hC.le).trans hsmall) (test j hj)
  have chain (m : ℕ) (hm : m ≤ N) :
      (∀ l, 1 ≤ l → l ≤ m+2 → M l ≤ δ) ∧
      M (m+2)+∑ j ∈ Finset.range m, cost j ≤ M 2+C*(∑ j ∈ Finset.range m, D (j+3)) := by
    induction m with
    | zero =>
      refine ⟨?_,by simp⟩
      intro l hl hi
      rcases (show l=1 ∨ l=2 by omega) with rfl|rfl
      · exact first
      · simpa using budget 0 (Nat.zero_le N)
    | succ m ih =>
      obtain ⟨old,spent⟩ := ih (by omega)
      have next : M (m+1+2)+∑ j ∈ Finset.range (m+1), cost j ≤
          M 2+C*(∑ j ∈ Finset.range (m+1), D (j+3)) := by
        rw [Finset.sum_range_succ,Finset.sum_range_succ]
        linarith only [spent,step m hm old]
      refine ⟨?_,next⟩
      intro l hl hi
      rcases hi.eq_or_lt with rfl|h
      · exact (le_add_of_nonneg_right (Finset.sum_nonneg
          (fun i hi => cost_pos i ((Finset.mem_range.mp hi).trans_le hm)))).trans
          (next.trans (budget (m+1) hm))
      · exact old l hl (by omega)
  have full := (chain N le_rfl).1
  refine ⟨full,?_,fun m hm => (chain m hm).2.trans (budget m hm)⟩
  rintro (_|i) lo hi
  · omega
  exact ((history i (by omega) (by omega) (fun l h hl => full l h (by omega))).trans_eq he).trans
    (min_le_left _ _)

end CNSAV.DiscreteInitial
