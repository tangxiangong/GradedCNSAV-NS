import CNSAV.Covariance
import CNSAV.StageError

/-! Midpoint errors with the actual Galerkin curve at all nodes, including
the two backward Euler starts. No derivative estimate is used at zero. -/

namespace CNSAV.Paper

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {u₀ : V} {u : ℝ → V}
    {U P : ℕ → V} {S : ℕ → ℝ} {N cut j : ℕ} {t : ℕ → ℝ} {τ α K R γ : ℝ}

/-- On both starting intervals the right endpoint is comparable to
the length of that individual step. -/
theorem Grid.start_scale (g : Grid N t τ α) (zero : t 0=0)
    (inc : ∀ i < N+2, t i < t (i+1)) {i : ℕ} (hi : i < 2) :
    t (i+1) ≤ (1+g.grade^2)*(t (i+1)-t i) := by
  have h := inc 0 (by omega)
  rw [zero] at h
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · rw [zero,sub_zero]
    exact le_mul_of_one_le_left h.le (le_add_of_nonneg_right (sq_nonneg _))
  · have h₂ := g.step_envelope zero inc (by omega : 1 < N+2) 0 (by omega)
    rw [zero] at h₂
    linarith only [h₂]

/-- Common constant for the scaled reference midpoint defect. -/
noncomputable def midCap (g : Grid N t τ α) (K R : ℝ) :=
  patchCap g K R+3*Flow.pointCap 2 K R*(1+g.grade^2)^2

/-- A common constant for the two starts and the regular terms in
the integrated midpoint estimate. -/
noncomputable def midCost (g : Grid N t τ α) (K R : ℝ) :=
  (midCap g K R)^2*(1+g.nodeRatio)

/-- The square-root scaling used in the gradient proof is exactly the
local power in the statement of the paper. -/
theorem midpoint_power {s a C x : ℝ} (hs : 0 < s)
    (h : Real.sqrt s*x ≤ C*(a/s)^2) : x ≤ C*a^2*s^(-(5/2:ℝ)) := by
  have q := Real.sqrt_pos.mpr hs
  rw [Real.rpow_neg hs.le, show (5/2:ℝ) = 2 + 1/2 by norm_num,
    Real.rpow_add hs,← Real.sqrt_eq_rpow, Real.rpow_two]
  rw [div_pow] at h
  field_simp at h ⊢
  linarith only [h]

variable (sol : WeightedTrajectory (N+2) cut t 1 γ u₀ J B U P S)
    (f : Flow J B u₀ u) (prod : Flow.Products J B K) (init : ‖u₀‖^2 ≤ R)
    (g : Grid N t τ α)
include f prod init

/-- Positivity of the midpoint constant and domination of regular and
startup contributions. -/
theorem Flow.mid_cap (g : Grid N t τ α) :
    0 ≤ midCap g K R ∧ patchCap g K R ≤ midCap g K R ∧
    3*Flow.pointCap 2 K R*(1+g.grade^2)^2 ≤ midCap g K R := by
  obtain ⟨a,b,c⟩ := f.patch_cap prod init g
  have hp := zero_le_one.trans (a.trans (b.trans c))
  unfold midCap
  exact ⟨by positivity,le_add_of_nonneg_right (by positivity),le_add_of_nonneg_left hp⟩

include sol
/-- The weighted stage differs from the true midpoint by the square
of the local relative step in the scaled gradient norm. -/
theorem Flow.midpoint {n : ℕ} (hn : n < N+2) :
    Real.sqrt (t (n+1))*‖J.symm (stageValue cut t (u ∘ t) (n+1)-midAt t u (n+1))‖ ≤
      midCap g K R*(relStep t n)^2 := by
  obtain ⟨_,regular,start⟩ := f.mid_cap prod init g
  by_cases lo : 2 ≤ n
  · exact (f.patch prod init g sol.origin sol.inc cut lo hn).mid.grad.trans
      (mul_le_mul_of_nonneg_right regular (sq_nonneg _))
  have inc := sol.inc n hn
  have hk := sub_pos.mpr inc
  have hs := sol.time_nonneg hn.le
  have ht := hs.trans_lt inc
  have small := lt_of_not_ge lo
  let m := (t n+t (n+1))/2
  have hm : 0 < m := by unfold m; positivity
  have ratio : Real.sqrt (t (n+1)) ≤ 2*Real.sqrt m := by
    rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt hm.le]
    exact ⟨by positivity,by unfold m; linarith⟩
  have h₁ := (f.pointwise prod init 2 (by decide : 0 ≤ 2) ht).2.2.1
  have h₂ := (f.pointwise prod init 2 (by decide : 0 ≤ 2) hm).2.2.1
  simp only [pow_zero,one_mul,iteratedDeriv_zero] at h₁ h₂
  have h₃ : 1 ≤ (1+g.grade^2)^2*(relStep t n)^2 := by
    rw [← mul_pow]
    apply one_le_pow₀
    rw [relStep,← mul_div_assoc,one_le_div ht]
    exact g.start_scale sol.origin sol.inc small
  have h₄ := (f.patch_cap prod init g).1
  have h₅ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 3*Flow.pointCap 2 K R by positivity)
  have hr := mul_le_mul_of_nonneg_right start (sq_nonneg (relStep t n))
  rw [euler_stage t _ small sol.starts,Function.comp_apply,midAt,Nat.add_sub_cancel,map_sub]
  apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.sqrt_nonneg _)).trans
  change Real.sqrt (t (n+1))*(‖J.symm (u (t (n+1)))‖+‖J.symm (u m)‖) ≤ _
  linarith only [h₁,h₂,h₅,hr,mul_le_mul_of_nonneg_right ratio (norm_nonneg (J.symm (u m)))]

/-- The integrated consistency inputs at both starts and every regular
step are consequences of the same pointwise estimate. -/
theorem Flow.midpoint_cost (hN : 0 < N) :
    let d := stageDeviation cut J t (u ∘ t) (midAt t u)
    d 1+d 2 ≤ midCost g K R*t 1 ∧
    ∀ j < N, d (j+3) ≤ midCost g K R*k t (j+3)*(residualSize t j)^2 := by
  intro d
  have mid (n : ℕ) (hn : n < N+2) :
      d (n+1) ≤ (midCap g K R)^2*k t (n+1)*((relStep t n)^2)^2 := by
    have hp := sol.time_nonneg (by omega : n+1 ≤ N+2)
    have sq := pow_le_pow_left₀ (show 0 ≤ Real.sqrt (t (n+1))*
      ‖J.symm (stageValue cut t (u ∘ t) (n+1)-midAt t u (n+1))‖ by positivity)
      (f.midpoint sol prod init g hn) 2
    rw [mul_pow,Real.sq_sqrt hp,mul_pow] at sq
    have hk : 0 ≤ k t (n+1) := sub_nonneg.mpr (sol.inc n hn).le
    unfold d stageDeviation
    linarith only [mul_le_mul_of_nonneg_left sq hk]
  constructor
  · have start (n : ℕ) (hn : n < 2) :
        d (n+1) ≤ (midCap g K R)^2*(t (n+1)-t n) := by
      have h := sol.inc n (by omega)
      have hs := sol.time_nonneg (by omega : n ≤ N+2)
      have hk := sub_pos.mpr h
      have hr : relStep t n ∈ Set.Icc (0:ℝ) 1 :=
        ⟨div_nonneg hk.le (hs.trans h.le),(div_le_one (hs.trans_lt h)).mpr (by linarith)⟩
      have hq := pow_le_one₀ (sq_nonneg _) (pow_le_one₀ hr.1 hr.2 (n := 2)) (n := 2)
      exact (mid n (by omega)).trans (mul_le_of_le_one_right (by
        simp only [k,Nat.add_sub_cancel]; positivity) hq)
    have h₂ : t 2 ≤ g.nodeRatio*t 1 :=
      (sol.inc 2 (by omega)).le.trans (g.adjacentNodes 0 hN).2
    have a := start 0 (by omega)
    rw [sol.origin] at a
    have h := sol.time_nonneg (by omega : 1 ≤ N+2)
    unfold midCost
    linarith only [a,start 1 (by omega),mul_le_mul_of_nonneg_left h₂ (sq_nonneg (midCap g K R)),
      mul_nonneg (sq_nonneg (midCap g K R)) h]
  · intro j hj
    apply (mid (j+2) (by omega)).trans
    have hk : 0 ≤ k t (j+3) := sub_nonneg.mpr (sol.inc (j+2) (by omega)).le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (sq_nonneg _) (le_add_of_nonneg_right (zero_le_one.trans g.nodeRatio_pos))) hk) (sq_nonneg _)

end CNSAV.Paper
