import CNSAV.CoerciveShift
import CNSAV.ExponentialPath

/-! Uniform real-variable smoothing of the regularized evolutions away from time zero. -/

namespace CNSAV.Spatial
open Set Filter
open scoped RealInnerProductSpace Topology

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {K L P G : W →L[ℝ] W} {a t s δ C h : ℝ} {m n j : ℕ}
variable [CompleteSpace W]

/-- A sequence of coercive regularizations with exact bounded
generators. No semigroup data or quantitative bounds are imposed. -/
structure Shifts (K P : W →L[ℝ] W) where
  /-- The unregularized inverse. -/
  inverse : Inverse K P
  /-- Scalar shifts. -/
  step : ℕ → ℝ
  /-- Each shift is strictly positive. -/
  pos : ∀ n, 0 < step n
  /-- Vanishing regularization. -/
  small : Tendsto step atTop (𝓝 0)
  /-- Negative generators of the bounded equations. -/
  gen : ℕ → W →L[ℝ] W
  /-- The shifted inverse equation. -/
  eq : ∀ n x, shifted K (step n) (gen n x)= -x

/-- Construct regularizations for every nonnegative symmetric
inverse on a Hilbert space, allowing a nontrivial null space. -/
theorem Inverse.shifts (p : Inverse K P) : Nonempty (Shifts K P) := by
  let d := fun n : ℕ => 1/((n:ℝ)+1)
  have h (n : ℕ) : 0 < d n := by unfold d; positivity
  choose G e using fun n => p.generator (h n)
  exact ⟨p,d,h,tendsto_one_div_add_atTop_nhds_zero_nat,G,e⟩

namespace Shifts
variable (u : Shifts K P)

/-- The jth derivative on the nth shift, in operator norm. -/
noncomputable def path (u : Shifts K P) (j n : ℕ) := exponentialJet (u.gen n) j

/-- The regularized solution operators are contractions. -/
theorem mass (n : ℕ) (ht : 0 ≤ t) (x : W) : ‖u.path 0 n t x‖ ≤ ‖x‖ :=
  (exponentialHeat (u.eq n)).mass (u.inverse.shifted (u.pos n)) x ht

/-- A common bound on a complete positive half-line at every
derivative order. Only the elementary weighted derivative test
for symmetric positive inverses is used. -/
theorem smoothing (j : ℕ) (ha : 0 < a) :
    ∃ C, 0 ≤ C ∧ ∀ n t, a < t → ‖u.path j n t‖ ≤ C := by
  induction j generalizing a with
  | zero =>
    refine ⟨1,zero_le_one,fun n t ht => ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_⟩
    intro x
    rw [one_mul]
    exact u.mass n (ha.trans ht).le x
  | succ j ih =>
    obtain ⟨C,hC,h⟩ := ih (half_pos ha)
    refine ⟨C/(a/2),by positivity,fun n t ht => ContinuousLinearMap.opNorm_le_bound _
      (by positivity) ?_⟩
    intro x
    have e := u.inverse.shifted (u.pos n)
    have h₁ := e.smooth (v := fun s => u.path (j+1) n s x)
      (u := fun s => u.path j n s x) (w := fun s => u.path (j+2) n s x)
      (half_pos (ha.trans ht)) (half_lt_self (ha.trans ht))
      (fun s _ => exponentialJet_strong _ _ _ _) (fun s _ => exponentialJet_strong _ _ _ _)
      (fun s _ => exponentialJet_equation (u.eq n) _ _ _)
    rw [div_mul_eq_mul_div,le_div_iff₀ (half_pos ha),mul_comm]
    apply le_trans (mul_le_mul_of_nonneg_right (by linarith only [ht] : a/2 ≤ t-t/2)
      (norm_nonneg _))
    exact h₁.trans (((u.path j n (t/2)).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (h n (t/2) (by linarith)) (norm_nonneg _)))

end Shifts

end CNSAV.Spatial
