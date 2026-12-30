import CNSAV.TimeTaylor
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! Uniform convergence of first derivatives on a separated half-line via a single Taylor difference. -/

namespace CNSAV.Spatial
open Set Filter
open scoped RealInnerProductSpace Topology

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {K L P G : W →L[ℝ] W} {a t s δ C h : ℝ} {m n j : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A common second derivative bound propagates the uniform Cauchy
property to first derivatives. The forward difference stays inside
the same open half-line. -/
theorem derivative_cauchy {u v w : ℕ → ℝ → E}
    (du : ∀ n s, HasDerivAt (u n) (v n s) s) (dv : ∀ n s, HasDerivAt (v n) (w n s) s)
    (bound : ∀ n s, a < s → ‖w n s‖ ≤ C) (hu : UniformCauchySeqOn u atTop (Ioi a)) :
    UniformCauchySeqOn v atTop (Ioi a) := by
  rw [Metric.uniformCauchySeqOn_iff] at hu ⊢
  intro ε he
  let M := 2*|C|+1
  let h := ε/(4*M)
  have hm : 0 < M := by unfold M; positivity
  have hh : 0 < h := by unfold h; positivity
  obtain ⟨N,hN⟩ := hu (h*ε/4) (by positivity)
  refine ⟨N,fun m h₁ n h₂ t ht => ?_⟩
  have ht' : a < t := ht
  have hp := le_add_of_nonneg_right (a := t) hh.le
  have hq := Paper.taylor_difference (v := fun t => u m t-u n t)
    (v' := fun t => v m t-v n t) (v'' := fun t => w m t-w n t) (C := M)
    (fun t _ => (du m t).sub (du n t)) (fun t _ => (dv m t).sub (dv n t))
    (fun s hs => (norm_sub_le _ _).trans (by
      unfold M
      linarith only [bound m s (ht'.trans_le hs.1),bound n s (ht'.trans_le hs.1),le_abs_self C]))
    (left_mem_Icc.mpr hp) (right_mem_Icc.mpr hp)
  rw [add_sub_cancel_left] at hq
  have hL := hN m h₁ n h₂ t ht
  have hU := hN m h₁ n h₂ (t+h) (ht'.trans_le hp)
  rw [dist_eq_norm] at hL hU ⊢
  have hM : 4*M*h=ε := mul_div_cancel₀ _ (by positivity)
  apply lt_of_mul_lt_mul_left _ hh.le
  rw [← Real.norm_of_nonneg hh.le,← norm_smul]
  apply (norm_le_norm_sub_add _ (u m (t+h)-u n (t+h)-(u m t-u n t))).trans_lt
  rw [norm_sub_rev,Real.norm_of_nonneg hh.le]
  linarith only [hq,hL,hU,norm_sub_le (u m (t+h)-u n (t+h)) (u m t-u n t),
    congrArg (fun z => z*h) hM,mul_pos hh he]

end CNSAV.Spatial
