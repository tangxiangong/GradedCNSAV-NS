import CNSAV.Startup

/-! The velocity estimate up to the last Oseen prediction. The input
bounds are estimates of separate spatial products, with no assumed
growth or rate for the error energy. -/
namespace CNSAV.Paper
open scoped RealInnerProductSpace BigOperators
open LocalLoad LocalAbsorption

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The estimates of the mean, weighted mean and convection terms at
one time level. The last two bounds are on linear maps applied to the
stage error and the difference of two advecting velocities, respectively. -/
def FrontInputs (J : H ≃L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] V)
    (cut : ℕ) (t : ℕ → ℝ) (U ref M F : ℕ → V) (K L : ℝ) (n : ℕ) : Prop :=
  let t' := t (n+1)
  let l := ((t'-t n)/t')^2
  let c := velocityWeight cut t n*(t'-t n)
  let Y := history t U n
  let Z := stageValue cut t ref (n+1)
  let C := correctedMean J Z (M n) (F n)
  let ξ := ‖err U ref n‖+‖err U ref (n-1)‖
  Real.sqrt t'*negativeNorm J (C-B (M n) (M n)) ≤ L*l ∧
  Real.sqrt t'*negativeNorm J (B Y (Z-M n)) ≤ L*l ∧
  (∀ a, stokesShift J 1 c a=U n → Real.sqrt t'*negativeNorm J (B Y a) ≤ L) ∧
  (∀ w, negativeNorm J (B Y w) ≤ K*‖w‖) ∧
  Real.sqrt t'*negativeNorm J (B (Y-M n) (M n)) ≤ K*Real.sqrt t'*ξ+L*l

/-- Uniform factor for the consistency terms after the Oseen elimination. -/
noncomputable def frontLoad {N t τ α} (g : Grid N t τ α) (γ : ℝ) (u₀ : V) (L : ℝ) :=
  3*L+scalarConstant g γ u₀*(t (N+2))^2*L

/-- Uniform coefficient of the graded fourth-power residual. -/
noncomputable def frontCost {N t τ α} (g : Grid N t τ α) (γ : ℝ) (u₀ : V) (L : ℝ) :=
  2*dualCost (negativeWeight g) ((4*α-3)/12)*(frontLoad g γ u₀ L)^2

variable [FiniteDimensional ℝ V] {N cut : ℕ} {t : ℕ → ℝ} {τ α γ L K b : ℝ}
    {u₀ : V} {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {U P ref M F : ℕ → V}
    {S : ℕ → ℝ}

/-- The actual momentum error and a dual bound on its right-hand side.
The bound on the SAV perturbation comes from the scalar equation. -/
theorem front_momentum (g : Grid N t τ α)
    (sol : WeightedTrajectory (N+2) cut t 1 γ u₀ J B U P S)
    (hγ : 0 ≤ γ) (hT : γ*t (N+2) ≤ 1) {n : ℕ} (hn : n < cut)
    (sem : Integrated J t ref M F n)
    (localData : FrontInputs J B cut t U ref M F K L n) :
    let e := err U ref
    let k := t (n+1)-t n
    let W := stageValue cut t e (n+1)
    let t' := t (n+1)
    ∃ f, (∀ x, ⟪e (n+1)-e n,x⟫+k*⟪stokes J W,x⟫=k*⟪f,x⟫) ∧
      Real.sqrt t'*negativeNorm J f ≤
        K*Real.sqrt t'*(‖W‖+‖e n‖+‖e (n-1)‖)+frontLoad g γ u₀ L*(k/t')^2 := by
  intro e k W t'
  let Z := stageValue cut t ref (n+1)
  let C := correctedMean J Z (M n) (F n)
  let Y := history t U n
  let χ := SAV.deviation γ t S n
  have hn' := hn.trans_le sol.last
  have ht : 0 < t' := (sol.time_nonneg hn'.le).trans_lt (sol.inc n hn')
  have hA := scalarConstant_nonneg g γ u₀
  have hx : |χ| ≤ scalarConstant g γ u₀*(t (N+2))^2*(k/t')^2 := by
    have h := scalar_early g sol hγ hT hn
    have hb := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le
      (nodes_mono sol.inc hn' le_rfl) 2) (sq_nonneg (k/t'))
    have h' : k^2 ≤ (t (N+2))^2*(k/t')^2 := by
      apply le_trans _ hb
      field_simp
      exact le_rfl
    exact ((le_add_of_nonneg_left (abs_nonneg _)).trans h).trans
      ((mul_le_mul_of_nonneg_left h' hA).trans_eq (by ring))
  obtain ⟨a,ha,hload⟩ := predicted_load sol hn
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := localData
  refine ⟨C-(B Y (stageValue cut t U (n+1))+χ • B Y a),?_,?_⟩
  · intro x
    have hh := momentum_error J (sol.advance n hn') sem
    dsimp only at hh
    rw [hload] at hh
    simpa only [inner_add_left,real_inner_smul_left,stokes_apply] using
      congrArg (fun v : V => ⟪v,x⟫) hh
  · rw [initial_split B _ W Z (M n) Y a C χ (stage_sub cut t U ref (n+1)),
      add_assoc ‖W‖]
    exact initial_dual_bound J B W Z (M n) Y a C hx (sq_nonneg _)
      (mul_nonneg hA (sq_nonneg _)) h₁ h₂ (h₃ a ha) (h₄ W) h₅

/-- Combined energy dominates its nodal part and the latter dominates
the time-weighted mass. -/
theorem combined_bounds (J : H ≃L[ℝ] V) (g : Grid N t τ α) (cut : ℕ) (e : ℕ → V)
    (zero : t 0=0) (inc : ∀ i < N+2, t i < t (i+1)) {n : ℕ} (hn : n ≤ N+2) :
    t n*‖e n‖^2 ≤ energy J g e n ∧ energy J g e n ≤ combined J g cut e n ∧
    (∑ i ∈ Finset.range n, gradientBudget cut J t e (i+1)) ≤ 4*combined J g cut e n := by
  have nonneg (i : ℕ) (hi : i ≤ N+2) : 0 ≤ t i := zero.ge.trans (nodes_mono inc (Nat.zero_le _) hi)
  have hp := energy_mass J (stokes J) (stokes_apply J) (zero_le_one.trans (negativeWeight_one g)) (t n) (e n)
  have he : 0 ≤ energy J g e n := (mul_nonneg (nonneg n hn) (sq_nonneg _)).trans hp
  have terms (i : ℕ) (hi : i ∈ Finset.range n) :
      0 ≤ expenditure cut J t e (i+1) ∧
      gradientBudget cut J t e (i+1) ≤ 4*expenditure cut J t e (i+1) := by
    have hi' := (Finset.mem_range.mp hi).trans_le hn
    have hk : 0 ≤ k t (i+1) := sub_nonneg.mpr (inc i hi').le
    have ht := nonneg (i+1) hi'
    unfold expenditure gradientBudget
    exact ⟨by positivity,by linarith only [mul_nonneg hk (sq_nonneg ‖e (i+1)‖)]⟩
  refine ⟨hp,le_add_of_nonneg_right (Finset.sum_nonneg fun i hi => (terms i hi).1),?_⟩
  have h := Finset.sum_le_sum (fun i hi => (terms i hi).2)
  rw [← Finset.mul_sum] at h
  unfold combined
  linarith only [h,he]

/-- One regular step on the initial interval, with the exact coefficient
used in the concave-power estimate. -/
theorem front_step (g : Grid N t τ α)
    (sol : WeightedTrajectory (N+2) cut t 1 γ u₀ J B U P S)
    (hγ : 0 ≤ γ) (hT : γ*t (N+2) ≤ 1) {n : ℕ} (hn : 2 ≤ n) (hc : n < cut)
    (hb : 0 ≤ b) (sem : Integrated J t ref M F n)
    (localData : FrontInputs J B cut t U ref M F K L n)
    (coeff : dualCost (negativeWeight g) ((4*α-3)/12)*(16*g.nodeRatio*K^2) ≤
      (4*α-3)/12/t (n+1)+b) :
    let H := combined J g cut (err U ref)
    let k := t (n+1)-t n
    H (n+1)-H n ≤ k*((4*α-3)/6/t (n+1)+b)*(H (n+1)+H n+H (n-1))+
      frontCost g γ u₀ L*k*((k/t (n+1))^2)^2 := by
  have hn' := hc.trans_le sol.last
  have hs : 0 < t n := by
    have ho := sol.inc 0 (by omega)
    rw [sol.origin] at ho
    exact ho.trans_le (nodes_mono sol.inc (by omega : 1 ≤ n) hn'.le)
  have ht := sol.inc n hn'
  have ht' := hs.trans ht
  have hr := sol.time_nonneg (show n-1 ≤ N+2 by omega)
  have hμ : 0 < 4*α-3 := by linarith [g.alphaLower]
  have hc₀ := g.adjacentNodes (n-2) (by omega)
  rw [show n-2+3=n+1 by omega,Nat.sub_add_cancel hn,show n-2+1=n-1 by omega] at hc₀
  have hC := TimeWeightedEnergy.coefficient_bound hs ht.le ((div_le_iff₀ hs).mpr hc₀.1)
  obtain ⟨f,hm,hf⟩ := front_momentum g sol hγ hT hc sem localData
  let e := err U ref
  have hw := regular_stage e hn hc hs ht
  change stageValue cut t e (n+1)=_ at hw
  rw [hw] at hm hf
  have he := vector_step_closure J (stokes J) (stokes_apply J) hr hs ht hμ g.nodeRatio_pos
    hc₀.1 hc₀.2 (negativeWeight_one g) hC (e (n+1)) (e n) (e (n-1)) f hm hf coeff
  dsimp only at he
  rw [← hw] at he
  have aux {i : ℕ} (hi : i ≤ N+2) := combined_bounds J g cut e sol.origin sol.inc hi
  have h₁ := (aux hn').2.1
  have h₂ := (aux hn'.le).2.1
  have h₃ := (aux (show n-1 ≤ N+2 by omega)).2.1
  have hpos : 0 ≤ (t (n+1)-t n)*((4*α-3)/6/t (n+1)+b) :=
    mul_nonneg (sub_nonneg.mpr ht.le) (by positivity)
  have hu := he.trans (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add h₁ h₂) h₃) hpos) le_rfl)
  apply le_trans _ hu
  dsimp only [combined,energy]
  rw [Finset.sum_range_succ,expenditure,gradientBudget,k,Nat.add_sub_cancel]
  dsimp only [e]
  exact le_of_eq (by ring)

end CNSAV.Paper
