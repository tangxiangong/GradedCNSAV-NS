import CNSAV.LinearEnergy
import CNSAV.DualProducts
import CNSAV.FrontProducts

/-! Residual of the computed velocity error on every Oseen step after the Euler starts. -/

namespace CNSAV.Paper
open scoped RealInnerProductSpace BigOperators
open LocalLoad DiscreteInitial

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {N n cut : ℕ} {t : ℕ → ℝ} {τ α K R C p γ a b ρ δ ε : ℝ}
    {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {Z : Seminorm ℝ V}
    {L D : V →ₗ[ℝ] V} {u₀ : V} {u : ℝ → V} {U P : ℕ → V} {S : ℕ → ℝ}

/-- Cancelling only the strictly positive step gives the actual
right hand side for the sequence U, including its Stokes part. -/
theorem linearLoad_eq {F : V} (ht : t n < t (n+1))
    (h : U (n+1)-U n+(t (n+1)-t n) • stokesOperator J (stageValue cut t U (n+1)) =
      (t (n+1)-t n) • F) : linearLoad J cut t U n=F := by
  have hh := congrArg (fun v : V => (t (n+1)-t n)⁻¹ • v) h
  simpa only [linearLoad,smul_add,inv_smul_smul₀ (sub_pos.mpr ht).ne'] using hh

/-- The dual norm of the actual time difference plus stiffness. The
only two supremum factors are those of the flux Y and the mean M.
The deviation estimate is used before any bound on the error itself. -/
theorem sharp_load [FiniteDimensional ℝ V] (g : Grid N t τ α)
    (sol : WeightedTrajectory (N+2) cut t 1 γ u₀ J B U P S)
    (init : ‖u₀‖^2 ≤ R) (hγ : 0 ≤ γ)
    (f : Flow J B u₀ u) (v : VelocityEstimates J B Z K)
    (lo : 2 ≤ n) (hn : n < cut) {Q : ℝ}
    (hQ : 0 ≤ Q) (hχ : |SAV.deviation γ t S n| ≤ Q*(relStep t n)^2)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (left : ∀ w, negativeNorm J (B (history t U n) w) ≤ a*‖w‖)
    (right : ∀ w, negativeNorm J (B w (meanAt t u n)) ≤ ‖w‖*b) :
    let e := err U (u ∘ t)
    let W := stageValue cut t e (n+1)
    let l := (relStep t n)^2
    let D := residualCost K (patchCap g K R) (historyFactor g) Q R
    negativeNorm J (linearLoad J cut t e n) ≤
      D*(a+b)*(‖W‖+‖e n‖+‖e (n-1)‖+l)+D*l/Real.sqrt (t (n+1)) := by
  intro e W l D
  let X := stageValue cut t (u ∘ t) (n+1)
  let M := meanAt t u n
  let Y := history t U n
  let F := correctedMean J X M (meanLoad B t u n)
  have hi := hn.trans_le sol.last
  have ht := sol.inc n hi
  have hs := (sol.time_nonneg hi.le).trans_lt ht
  obtain ⟨v₀,hv,hload⟩ := predicted_load sol hn
  have h := momentum_error J (sol.advance n hi) (f.integrated ht)
  dsimp only at h
  rw [hload] at h
  have hm := (shift_estimates (shift_positive cut (sol.time_nonneg hi.le) ht) hv).1.mass
  have d := f.patch v.products init g sol.origin sol.inc cut lo hi
  rw [linearLoad_eq ht h,initial_split B _ W X M Y v₀ _ _
    (stage_sub cut t U (u ∘ t) (n+1)),add_assoc ‖W‖ ‖e n‖]
  exact dual_products J B W X M Y v₀ F hs (sq_nonneg _)
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) ha hb hQ hχ
    (hm.trans (joint_mass sol init hγ hi.le).1) (d.consistency v f.cont ht hs).1
    d.stage.mass (d.mass_difference g sol.origin sol.inc lo hi U) left right

end CNSAV.Paper
