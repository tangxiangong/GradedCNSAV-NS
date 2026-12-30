import CNSAV.ShiftSequence
import CNSAV.DerivativeCauchy

/-! Operator limits of all differentiated regularized paths on positive half-lines. -/

namespace CNSAV.Spatial
open Set Filter
open scoped RealInnerProductSpace Topology

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {K L P G : W →L[ℝ] W} {a t s δ C h : ℝ} {m n j : ℕ}
variable [CompleteSpace W]
namespace Shifts
variable (u : Shifts K P)

/-- The comparison of two shifted solutions is controlled by the
difference of the shifts, with no individual inverse norm. -/
theorem cauchy_zero (ha : 0 < a) : UniformCauchySeqOn (u.path 0) atTop (Ioi a) := by
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε he
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp u.small.cauchySeq (ε*a/320) (by positivity)
  refine ⟨N,fun m hm n hn t ht => ?_⟩
  have hp := ha.trans ht
  have h := heat_difference (exponentialHeat (u.eq m)) (exponentialHeat (u.eq n))
    (u.inverse.shifted (u.pos m)) (u.inverse.shifted (u.pos n))
    hp (abs_nonneg (u.step m-u.step n)) (h := 1) (by simpa using shifted_diff K (u.step m) (u.step n))
  have hmn := hN m hm n hn
  rw [Real.dist_eq] at hmn
  rw [dist_eq_norm]
  apply lt_of_le_of_lt (h.trans (min_le_right _ _))
  rw [div_lt_iff₀ hp,one_pow,mul_one]
  linarith only [hmn,mul_lt_mul_of_pos_left (show a < t from ht) he]

/-- Every operator derivative is uniformly Cauchy away from zero.
The induction uses two more derivatives solely for the common
Taylor bound, never an initial derivative. -/
theorem cauchy (j : ℕ) (ha : 0 < a) : UniformCauchySeqOn (u.path j) atTop (Ioi a) := by
  induction j with
  | zero => exact u.cauchy_zero ha
  | succ j ih =>
    obtain ⟨C,_,h⟩ := u.smoothing (j+2) ha
    exact derivative_cauchy (v := u.path (j+1)) (w := u.path (j+2))
      (fun _ _ => exponentialJet_deriv _ _ _) (fun _ _ => exponentialJet_deriv _ _ _) h ih

/-- Positive-time limit of the regularized jth derivative. Its
values at nonpositive times will not be used. -/
noncomputable def limit (u : Shifts K P) (j : ℕ) (s : ℝ) :=
  limUnder atTop (fun n => u.path j n s)

/-- Operator-norm convergence at each positive time. -/
theorem converges (j : ℕ) (ht : 0 < t) :
    Tendsto (fun n => u.path j n t) atTop (𝓝 (u.limit j t)) := by
  have h : CauchySeq (fun n => u.path j n t) :=
    (u.cauchy j (half_pos ht)).cauchy_map (half_lt_self ht)
  exact h.tendsto_limUnder

/-- Differentiation commutes with the limit at every positive
time by uniform convergence on the open half-line starting at t/2. -/
theorem differentiates (j : ℕ) (ht : 0 < t) :
    HasDerivAt (u.limit j) (u.limit (j+1) t) t := by
  have h (i : ℕ) (s : ℝ) (hs : s ∈ Ioi (t/2)) := u.converges i ((half_pos ht).trans hs)
  exact hasDerivAt_of_tendstoUniformlyOn isOpen_Ioi
    ((u.cauchy (j+1) (half_pos ht)).tendstoUniformlyOn_of_tendsto (h (j+1)))
    (Eventually.of_forall (fun n s _ => exponentialJet_deriv (u.gen n) j s)) (h j)
    (half_lt_self ht)

end Shifts

end CNSAV.Spatial
