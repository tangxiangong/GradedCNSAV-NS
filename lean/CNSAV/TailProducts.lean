import CNSAV.Separated

/-! Products and work on ordinary CN intervals. Both velocity factors
are the same computed extrapolation. Consistency is measured against the
integral mean, including its quadratic fluctuation. -/

namespace CNSAV.Paper
open scoped RealInnerProductSpace BigOperators
open DiscreteInitial

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {N n i j cut : ℕ} {t : ℕ → ℝ} {τ α K R C p γ a b ρ δ ε : ℝ}
    {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {Z : Seminorm ℝ V}
    {L D : V →ₗ[ℝ] V} {u₀ z : V} {u : ℝ → V} {U P : ℕ → V} {S : ℕ → ℝ}
open LocalLoad

/-- Conversion from relative to absolute step size on a separated interval. -/
theorem relative_to_step (ha : 0 < a) (ht : a ≤ t (n+1)) :
    (relStep t n)^2 ≤ 1/a^2*(t (n+1)-t n)^2 := by
  rw [relStep,div_pow,div_eq_mul_one_div,mul_comm]
  exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ ha.le ht 2)) (sq_nonneg _)

/-- Uniform coefficient for the absolute consistency error on a late step. -/
noncomputable def tailCap (g : Grid N t τ α) (K R a : ℝ) :=
  let C := patchCap g K R
  let Y := lateValue g K R a
  let D := historyFactor g+C/a^2
  let E := (K*C^2+C)/Real.sqrt a/a^2
  max (E+2*Y*D) (max (Y*(historyFactor g*(2*(R+1)))) (Y^2*(2*D)))

/-- The corrected mean minus the doubly extrapolated load is controlled
in the weak norm by two mass differences and the covariance residual. -/
theorem tail_difference (v : VelocityEstimates J B Z K)
    {X Y M : V} {s x y : ℝ} (hy : Z Y ≤ s) (hm : Z M ≤ s)
    (hd : ‖Y-M‖ ≤ x) (hc : negativeNorm J (X-B M M) ≤ y) :
    negativeNorm J (X-B Y Y) ≤ y+2*s*x := by
  have h := (apply_nonneg _ _).trans hy
  have h₁ := (v.left Y (Y-M)).trans (mul_le_mul hy hd (norm_nonneg _) h)
  have h₂ := (v.right (Y-M) M).trans (mul_le_mul hd hm (apply_nonneg _ _)
    ((norm_nonneg _).trans hd))
  have eq : X-B Y Y=X-B M M-B Y (Y-M)-B (Y-M) M := by
    rw [map_sub,map_sub,ContinuousLinearMap.sub_apply]
    abel
  rw [eq]
  exact (negative_sub J _ _).trans
    ((add_le_add ((negative_sub J _ _).trans (add_le_add hc h₁)) h₂).trans_eq (by ring))

/-- Work of the actual late load on the weighted reference stage,
after subtracting the extrapolation in its second slot. -/
theorem tail_work (v : VelocityEstimates J B Z K) {X Y M : V} {s x : ℝ}
    (hy : Z Y ≤ s) (hx : ‖X-M‖ ≤ x) (hd : ‖Y-M‖ ≤ x) :
    |⟪B Y Y,X-Y⟫| ≤ s^2*(2*x) := by
  have h := (apply_nonneg _ _).trans hy
  have h₁ := (v.mass Y Y).trans (mul_le_mul hy ((v.grad Y).trans hy) (norm_nonneg _) h)
  have h₂ : ‖X-Y‖ ≤ 2*x := by
    have hi := (norm_sub_le (X-M) (Y-M)).trans (add_le_add hx hd)
    rw [sub_sub_sub_cancel_right,← two_mul] at hi
    exact hi
  rw [pow_two]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity))

variable (sol : WeightedTrajectory (N+2) cut t 1 γ u₀ J B U P S)
    (init : ‖u₀‖^2 ≤ R) (hγ : 0 ≤ γ) (f : Flow J B u₀ u) (g : Grid N t τ α)
    (v : VelocityEstimates J B Z K)
include sol init hγ f v

/-- Construct all the tail estimates. The time weights have been
removed using only the two separated restart nodes. -/
theorem tail_products (ha : 0 < a) (hj : 2 ≤ j) (before : j ≤ cut) (sep : a ≤ t (j-1))
    (lo : cut ≤ n) (hi : n < N+2) (prev : Ready j (fun i => Z (err U (u ∘ t) i)) (n+1))
    (hcap : tailCap g K R a ≤ b) :
    TailInputs J B cut t U (u ∘ t) (meanAt t u) (meanLoad B t u) b n := by
  let M := meanAt t u n
  let Y := history t U n
  let X := stageValue cut t (u ∘ t) (n+1)
  let F := correctedMean J X M (meanLoad B t u n)
  let A := patchCap g K R
  let s := lateValue g K R a
  let H' := historyFactor g
  let D := H'+A/a^2
  let E := (K*A^2+A)/Real.sqrt a/a^2
  let l := (t (n+1)-t n)^2
  let ξ := ‖err U (u ∘ t) n‖+‖err U (u ∘ t) (n-1)‖
  have hn := before.trans lo
  have hl := hj.trans hn
  have ht := separated_time sol sep (by omega : j-1 ≤ n+1) hi
  have hb := ha.trans_le ht
  obtain ⟨hy,hm⟩ := late_bounds sol init f g v ha hj sep hn hi prev
  have hs : 0 ≤ s := (apply_nonneg _ _).trans hy
  have hK := zero_le_one.trans v.one
  have hH : 0 ≤ H' := zero_le_one.trans g.history_one
  have hξ : 0 ≤ ξ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have h₀ : 0 ≤ l := sq_nonneg _
  have hq := add_nonneg hξ h₀
  have h := f.patch_cap v.products init g
  have hA : 0 ≤ A := zero_le_one.trans (h.1.trans (h.2.1.trans h.2.2))
  have caps : E+2*s*D ≤ b ∧ s*(H'*(2*(R+1))) ≤ b ∧ s^2*(2*D) ≤ b := by
    simpa only [tailCap,max_le_iff] using hcap
  obtain ⟨hv,hg,hw⟩ := caps
  have d := f.patch v.products init g sol.origin sol.inc cut hl hi
  have hr := relative_to_step ha ht
  have hr' : A*(relStep t n)^2 ≤ A/a^2*l :=
    (mul_le_mul_of_nonneg_left hr hA).trans_eq (by unfold l; ring)
  have hh : H'*ξ+A/a^2*l ≤ D*(ξ+l) := by
    unfold D
    linarith only [mul_nonneg hH h₀,mul_nonneg (div_nonneg hA (sq_nonneg a)) hξ]
  have hY : ‖Y-M‖ ≤ D*(ξ+l) :=
    (d.mass_difference g sol.origin sol.inc hl hi U).trans
      ((add_le_add le_rfl hr').trans hh)
  have hX : ‖X-M‖ ≤ D*(ξ+l) :=
    (d.stage.mass.trans hr').trans ((le_add_of_nonneg_left (mul_nonneg hH hξ)).trans hh)
  have hF : negativeNorm J (F-B M M) ≤ E*(ξ+l) := by
    have h₁ := (d.consistency v f.cont (sol.inc n hi) hb).1
    have h₂ := remove_sqrt ha ht (show 0 ≤ negativeNorm J (F-B M M) from norm_nonneg _) h₁
    have h₃ : (relStep t n)^2 ≤ 1/a^2*(ξ+l) :=
      hr.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hξ) (by positivity))
    apply h₂.trans
    have hh' := mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ (K*A^2+A)/Real.sqrt a)
    change (K*A^2+A)*(relStep t n)^2/Real.sqrt a ≤ _
    unfold E
    convert hh' using 1 <;> ring
  refine ⟨?_,?_,?_⟩
  · exact (tail_difference v hy hm hY hF).trans
      ((le_of_eq (by unfold s; ring)).trans (mul_le_mul_of_nonneg_right hv hq))
  · exact (v.left Y Y).trans ((mul_le_mul hy (history_mass sol init hγ g hi)
      (norm_nonneg _) hs).trans hg)
  · exact (tail_work v hy hX hY).trans
      ((le_of_eq (by unfold s; ring)).trans (mul_le_mul_of_nonneg_right hw hq))

end CNSAV.Paper
