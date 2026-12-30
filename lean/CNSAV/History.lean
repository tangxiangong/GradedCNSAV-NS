import CNSAV.MidpointReference

/-! Transfer of the regular two-step history to the earlier mass errors
and the clipped gradient energies. No estimate is needed at time zero. -/

namespace CNSAV.Paper
variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {N n cut : ℕ} {t : ℕ → ℝ} {τ α C D : ℝ}
    {J : H ≃L[ℝ] V} {U ref : ℕ → V} {u : ℝ → V}

/-- Uniform majorant for both affine coefficients in the extrapolation. -/
noncomputable def historyFactor (g : Grid N t τ α) := 1+g.stepRatio

/-- Bound the actual extrapolation in any spatial seminorm. -/
theorem Grid.history_le (g : Grid N t τ α) (zero : t 0=0)
    (inc : ∀ i < N+2, t i < t (i+1)) (lo : 2 ≤ n) (hi : n < N+2)
    (Z : Seminorm ℝ V) (U : ℕ → V) :
    Z (history t U n) ≤ historyFactor g*(Z (U n)+Z (U (n-1))) := by
  obtain ⟨_,ha,_,_,step⟩ := g.patch_geometry zero inc lo hi
  let r := (t (n+1)-t n)/(t n-t (n-1))
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr (inc n hi).le) (sub_nonneg.mpr ha.le)
  have hu : r ≤ g.stepRatio := (div_le_iff₀ (sub_pos.mpr ha)).mpr step
  rw [history,if_neg (not_lt.mpr lo)]
  apply (map_sub_le_add Z _ _).trans
  change Z ((1+r/2) • U n)+Z ((r/2) • U (n-1)) ≤ _
  rw [map_smul_eq_mul,map_smul_eq_mul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ 1+r/2),abs_of_nonneg (by positivity : 0 ≤ r/2),mul_add]
  unfold historyFactor
  exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (apply_nonneg _ _))
    (mul_le_mul_of_nonneg_right (by linarith) (apply_nonneg _ _))

/-- Extrapolation commutes with differencing the computed and reference histories. -/
theorem history_sub (t : ℕ → ℝ) (U ref : ℕ → V) (n : ℕ) :
    history t U n-history t ref n = history t (err U ref) n := by
  unfold history err
  split
  · rfl
  · module

/-- The error of a history against an exact mean consists of errors
at two preceding nodes and an affine consistency remainder. -/
theorem Grid.history_difference (g : Grid N t τ α) (zero : t 0=0)
    (inc : ∀ i < N+2, t i < t (i+1)) (lo : 2 ≤ n) (hi : n < N+2)
    (Z : Seminorm ℝ V) (U ref : ℕ → V) (M : V) :
    Z (history t U n-M) ≤ historyFactor g*(Z (err U ref n)+Z (err U ref (n-1)))+
      Z (history t ref n-M) := by
  rw [← sub_add_sub_cancel (history t U n) (history t ref n) M,history_sub]
  exact (map_add_le_add Z _ _).trans (add_le_add (g.history_le zero inc lo hi Z _) le_rfl)

/-- Three summands cost at most three times the sum of their squares. -/
theorem three_squares {a b c x : ℝ} (hx : 0 ≤ x) (h : x ≤ a+b+c) :
    x^2 ≤ 3*(a^2+b^2+c^2) := by
  linarith only [pow_le_pow_left₀ hx h 2,sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (a-c)]

/-- Mass and gradient history coefficients. The factor D bounds the
ratio of the new node to either preceding clipped time. -/
noncomputable def historyCost (g : Grid N t τ α) (C D : ℝ) :=
  3*((historyFactor g)^2*D^2+C^2)

variable [CompleteSpace H] [CompleteSpace V] (g : Grid N t τ α) (zero : t 0=0)
    (inc : ∀ i < N+2, t i < t (i+1)) (lo : 2 ≤ n) (hi : n < N+2)
    (d : Patch J u t cut n C)
include g zero inc lo hi d

/-- Unsquared history bound used in both parts of the velocity comparison. -/
theorem Patch.mass_difference (U : ℕ → V) :
    ‖history t U n-meanAt t u n‖ ≤
      historyFactor g*(‖err U (u ∘ t) n‖+‖err U (u ∘ t) (n-1)‖)+C*(relStep t n)^2 :=
  (g.history_difference zero inc lo hi (normSeminorm ℝ V) U (u ∘ t) _).trans
    (add_le_add le_rfl d.extrap.mass)

/-- Mass history estimate for the Stokes residual. -/
theorem Patch.mass_history (U : ℕ → V) :
    ‖history t U n-meanAt t u n‖^2 ≤
      historyCost g C 1*(pastMass (err U (u ∘ t)) n+((relStep t n)^2)^2) := by
  have h := d.mass_difference g zero inc lo hi U
  rw [mul_add] at h
  have hn := three_squares (norm_nonneg _) h
  unfold pastMass historyCost
  have a := mul_nonneg (sq_nonneg (historyFactor g)) (sq_nonneg ((relStep t n)^2))
  have b := mul_nonneg (sq_nonneg C)
    (add_nonneg (sq_nonneg ‖err U (u ∘ t) n‖) (sq_nonneg ‖err U (u ∘ t) (n-1)‖))
  linarith only [a,b,hn]

omit g zero inc lo hi d [CompleteSpace H] [CompleteSpace V] in
private theorem weighted_component (J : H ≃L[ℝ] V) (e : ℕ → V) {i : ℕ} {b A : ℝ}
    (hp : 0 < b) (h : b ≤ D*clipped cut t i) :
    (Real.sqrt b*(A*‖J.symm (e i)‖))^2 ≤ A^2*D^2*(gradEnergy cut J t e i/b) := by
  have p := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le h 2)
    (mul_nonneg (sq_nonneg A) (sq_nonneg ‖J.symm (e i)‖))
  rw [mul_pow,Real.sq_sqrt hp.le,gradEnergy,← mul_div_assoc,le_div_iff₀ hp]
  linarith only [p]

/-- Gradient history estimate with the actual clipped energy. It keeps
the factor 1/t multiplying the two earlier gradient energies. -/
theorem Patch.gradient_history (U : ℕ → V)
    (h₁ : t (n+1) ≤ D*clipped cut t n) (h₂ : t (n+1) ≤ D*clipped cut t (n-1)) :
    t (n+1)*‖J.symm (history t U n-meanAt t u n)‖^2 ≤
      historyCost g C D*(((relStep t n)^2)^2+pastGrad cut J t (err U (u ∘ t)) n/t (n+1)) := by
  let b := t (n+1)
  let q := historyFactor g
  let e := err U (u ∘ t)
  let x := ‖J.symm (history t U n-meanAt t u n)‖
  obtain ⟨hc,ha,_⟩ := g.patch_geometry zero inc lo hi
  have hb : 0 < b := hc.trans (ha.trans (inc n hi))
  let Z := (normSeminorm ℝ H).comp J.symm.toLinearEquiv.toLinearMap
  have h := g.history_difference zero inc lo hi Z U (u ∘ t) (meanAt t u n)
  have h' : Real.sqrt b*x ≤ Real.sqrt b*(q*‖J.symm (e n)‖)+
      Real.sqrt b*(q*‖J.symm (e (n-1))‖)+C*(relStep t n)^2 := by
    have h₃ := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg b)
    rw [mul_add] at h₃
    apply (h₃.trans (add_le_add le_rfl d.extrap.grad)).trans_eq
    rw [mul_add,mul_add]
    rfl
  have sq := three_squares (mul_nonneg (Real.sqrt_nonneg b) (norm_nonneg _)) h'
  rw [mul_pow,Real.sq_sqrt hb.le] at sq
  have m := weighted_component J e (A := q) hb h₁
  have r := weighted_component J e (A := q) hb h₂
  let G := gradEnergy cut J t e
  have extra := mul_nonneg (sq_nonneg C) (div_nonneg
    (show 0 ≤ G n+G (n-1) by unfold G gradEnergy; positivity) hb.le)
  rw [add_div] at extra
  have extra' := mul_nonneg (mul_nonneg (sq_nonneg q) (sq_nonneg D)) (sq_nonneg ((relStep t n)^2))
  change b*x^2 ≤ 3*(q^2*D^2+C^2)*(((relStep t n)^2)^2+(G n+G (n-1))/b)
  rw [add_div]
  unfold G at extra ⊢
  linarith only [sq,m,r,extra,extra']

end CNSAV.Paper
