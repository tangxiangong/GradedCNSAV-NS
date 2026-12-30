import CNSAV.JetBounds

/-! Pointwise and integrated estimates by induction on the time derivative.
The formulas for the majorants are independent of the dimension, the mesh,
the particular solution and even the length of the forward time interval. -/

namespace CNSAV.Paper.Flow
open Finset Set MeasureTheory
open scoped RealInnerProductSpace

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {u₀ : V} {u : ℝ → V}
    {j k : ℕ} {t T K M L : ℝ}

/-- Result of the mass test, including its integrated gradient term. -/
noncomputable def massCap (j : ℕ) (K M : ℝ) :=
  (1+M)*Real.exp (massFactor j K M * M)

/-- Coefficient of the integrable density in the second test. -/
noncomputable def strongFactor (j : ℕ) (K L : ℝ) :=
  2*j+2+(weightSum j)^4*K^2*L^2

/-- Integrated and pointwise gradient majorant. The factor two accounts
for retaining one half of the higher dissipation. -/
noncomputable def strongCap (j : ℕ) (K L : ℝ) :=
  2*Real.exp (strongFactor j K L * L)

/-- Coefficient positivity holds without strict positivity of the convection constant. -/
theorem massFactor_pos (j : ℕ) (hK : 0 ≤ K) (M : ℝ) : 0 < massFactor j K M := by
  unfold massFactor
  positivity

private theorem strongFactor_pos (j : ℕ) (K L : ℝ) : 0 < strongFactor j K L := by
  unfold strongFactor
  positivity

variable (f : Flow J B u₀ u) (prod : Products J B K) (old : Bounds J u j T M)
include f prod old

/-- The mass part of the induction. The singular weight derivative is
integrated against the preceding dissipation, including at the first order. -/
theorem mass_bound (init : ‖u₀‖^2 ≤ M) (ht : t ∈ Icc 0 T) :
    massSq u j t + (∫ s in (0:ℝ)..t, gradSq J u j s) ≤ massCap j K M := by
  let C := massFactor j K M
  have hC : 0 ≤ C := (massFactor_pos _ prod.nonneg _).le
  have hz : massSq u j 0 ≤ M := by
    cases j with
    | zero => simpa [massSq,jet,f.initial] using init
    | succ j => simp [massSq,jet,zero_le_one.trans old.one]
  have h : (∫ s in (0:ℝ)..t, C * lowerCost J u j s) ≤ C*M := by
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (old.total t ht) hC
  refine (integral_energy ht.1 (f.densities j).1 (f.densities j).2.1
    (continuous_const.mul (f.cost_cont j)) ?_ (fun _ _ => grad_nonneg _ _ _ _)
    (fun _ hs => mul_nonneg hC (cost_nonneg _ _ _ hs.1)) (sq_nonneg _) h).trans
      (mul_le_mul_of_nonneg_right (add_le_add_left hz 1) (Real.exp_pos _).le)
  intro s hs
  refine ⟨_,f.mass_derivative j hs.1,?_⟩
  have a := f.weak_load prod old (show s ∈ Icc 0 T from ⟨hs.1.le,hs.2.le.trans ht.2⟩)
  have b := weight_source J u j hs.1
  have c := mul_nonneg (show 0 ≤ 2*(j:ℝ)*lowerCost J u j s from
    mul_nonneg (by positivity) (cost_nonneg _ _ _ hs.1.le))
    (show 0 ≤ massSq u j s from sq_nonneg _)
  unfold C massFactor
  linarith only [a,b,c]

omit f prod old in
private theorem square_young {x a d b w : ℝ} (ht : 0 ≤ t)
    (hx : 0 ≤ x) (h : x ≤ w*b) (hB : b^2 ≤ K*a*d*L) :
    t*x^2 ≤ t*d^2/4+w^4*K^2*a^2*L*(t*L) := by
  have h₁ := pow_le_pow_left₀ hx h 2
  rw [mul_pow] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left hB (sq_nonneg _))
  have h₃ := mul_nonneg ht (sq_nonneg (d/2-w^2*K*a*L))
  linarith only [h₃,mul_le_mul_of_nonneg_left h₂ ht]

/-- Young's inequality before the gradient test. Its small coefficient
is attached to the advecting Stokes image. The remaining term uses a
current gradient only as an integrable coefficient. -/
theorem strong_load (hM : M ≤ L) (hcur : massSq u j t ≤ L) (ht : t ∈ Icc 0 T) :
    t*‖rate u j t + stokesOperator J (jet u j t)‖^2 ≤
      (diss J u j t + lowerCost J u j t)/4 +
      (weightSum j)^4*K^2*L^2*(gradSq J u j t+lowerCost J u j t)*(1+t*gradSq J u j t) := by
  let S := lowerCost J u j t
  let g := gradSq J u j t
  have hL := old.one.trans hM
  have hL₀ : 0 ≤ L := by linarith
  have hS : 0 ≤ S := cost_nonneg _ _ _ ht.1
  have hg : 0 ≤ g := grad_nonneg _ _ _ _
  have ht₀ := ht.1
  rw [f.scaled_equation, norm_neg]
  obtain ⟨k,hk,h⟩ := maximal_term j (fun k => B (jet u k t) (jet u (j-k) t))
  have e := square_young ht₀ (norm_nonneg _) h (prod.strong _ _)
  have h₁ : t*‖stokesOperator J (jet u k t)‖^2 ≤ diss J u j t+S := by
    have b : t*‖stokesOperator J (jet u k t)‖^2 ≤ diss J u k t :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) ht₀
    rcases hk.eq_or_lt with rfl|hk'
    · exact b.trans (le_add_of_nonneg_right hS)
    · exact b.trans ((cost_component J u hk' ht₀).2.trans
        (le_add_of_nonneg_left (diss_nonneg _ _ _ ht₀)))
  have h₂ : massSq u k t ≤ L := by
    rcases hk.eq_or_lt with rfl|hk'
    · exact hcur
    · exact (old.mass k hk' t ht).trans hM
  have h₃ : gradSq J u (j-k) t ≤ g+S ∧ t*gradSq J u (j-k) t ≤ L*(1+t*g) := by
    rcases (Nat.sub_le j k).eq_or_lt with hk'|hk'
    · rw [hk']
      exact ⟨le_add_of_nonneg_right hS, (le_add_of_nonneg_left zero_le_one).trans
        (le_mul_of_one_le_left (by positivity) hL)⟩
    · exact ⟨(cost_component J u hk' ht₀).1.trans (le_add_of_nonneg_left hg),
        ((old.grad _ hk' t ht).trans hM).trans (le_mul_of_one_le_right hL₀
          (le_add_of_nonneg_right (by positivity)))⟩
  apply e.trans
  refine add_le_add (div_le_div_of_nonneg_right h₁ (by norm_num)) ?_
  have h₄ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (weightSum j)^4*K^2 by positivity)
  have h₅ := mul_le_mul h₄ h₃.1 (grad_nonneg _ _ _ _) (by positivity)
  refine (mul_le_mul h₅ h₃.2 (mul_nonneg ht₀ (grad_nonneg _ _ _ _)) (by positivity)).trans_eq ?_
  dsimp only [S,g]
  ring


/-- After the mass test the coefficient in the gradient test is
integrable, with no logarithmic loss at the initial point. -/
theorem strong_bound (hM : M ≤ L)
    (cur : ∀ s ∈ Icc 0 T, massSq u j s ≤ L)
    (ht : t ∈ Icc 0 T)
    (budget : (∫ s in (0:ℝ)..t, gradSq J u j s) +
       (∫ s in (0:ℝ)..t, lowerCost J u j s) ≤ L) :
    t*gradSq J u j t + (∫ s in (0:ℝ)..t, diss J u j s) ≤ strongCap j K L := by
  let C := strongFactor j K L
  let a s := C*(gradSq J u j s+lowerCost J u j s)
  have hc : 0 ≤ C := (strongFactor_pos _ _ _).le
  have cg := (f.densities j).2.1
  have cd := (f.densities j).2.2
  have cs := f.cost_cont j
  have ca : Continuous a := continuous_const.mul (cg.add cs)
  have ha : (∫ s in (0:ℝ)..t, a s) ≤ C*L := by
    unfold a
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (cg.intervalIntegrable _ _) (cs.intervalIntegrable _ _)]
    exact mul_le_mul_of_nonneg_left budget hc
  have h (s : ℝ) (hs : s ∈ Ioo 0 t) : ∃ v,
      HasDerivAt (fun x => x*gradSq J u j x) v s ∧
      v + (1/2)*diss J u j s ≤ a s*(1+s*gradSq J u j s) := by
    have hst : s ∈ Icc 0 T := ⟨hs.1.le,hs.2.le.trans ht.2⟩
    refine ⟨_,f.grad_derivative j hs.1,?_⟩
    have hload := f.strong_load prod old hM (cur s hst) hst
    have hs₀ := cost_nonneg J u j hs.1.le
    have hg := grad_nonneg J u j s
    have hd := diss_nonneg J u j hs.1.le
    have extra := mul_nonneg (show 0 ≤ (2*(j:ℝ)+2)*(gradSq J u j s+lowerCost J u j s)
      from mul_nonneg (by positivity) (add_nonneg hg hs₀)) (mul_nonneg hs.1.le hg)
    have hjs := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hs₀
    unfold a C strongFactor
    linarith only [hload,hs₀,hg,hd,extra,hjs]
  have hi := integral_energy (e := fun s => s*gradSq J u j s) (d := fun s => (1/2)*diss J u j s)
    ht.1 (continuous_id.mul cg) (continuous_const.mul cd) ca h
    (fun s hs => mul_nonneg (by norm_num) (diss_nonneg _ _ _ hs.1))
    (fun s hs => mul_nonneg hc (add_nonneg (grad_nonneg _ _ _ _) (cost_nonneg _ _ _ hs.1)))
    (by simp) ha
  simp only [intervalIntegral.integral_const_mul,zero_mul,add_zero,one_mul] at hi
  unfold strongCap
  unfold C at hi
  linarith only [hi,mul_nonneg ht.1 (grad_nonneg J u j t)]

/-- One order of the induction. Both constants are selected before
specifying a triangulation or evaluating either test. -/
theorem next_bounds (init : ‖u₀‖^2 ≤ M) :
    let L := M + massCap j K M
    Bounds J u (j+1) T (L+strongCap j K L) := by
  intro L
  have hM := old.one
  have hp : 0 ≤ M := by linarith
  have he : 0 ≤ massCap j K M := by unfold massCap; positivity
  have hL : M ≤ L := le_add_of_nonneg_right he
  have hd : 0 ≤ strongCap j K L := by unfold strongCap; positivity
  have hD : L ≤ L+strongCap j K L := le_add_of_nonneg_right hd
  have hm s (hs : s ∈ Icc 0 T) : massSq u j s ≤ L := by
    have h := f.mass_bound prod old init hs
    have hg := intervalIntegral.integral_nonneg (μ := volume) (f := gradSq J u j)
      hs.1 (fun _ _ => grad_nonneg _ _ _ _)
    unfold L
    linarith only [h,hg,hp]
  have budget s (hs : s ∈ Icc 0 T) :
      (∫ x in (0:ℝ)..s, gradSq J u j x)+(∫ x in (0:ℝ)..s, lowerCost J u j x) ≤ L := by
    unfold L
    have hx : 0 ≤ massSq u j s := sq_nonneg _
    linarith only [f.mass_bound prod old init hs,old.total s hs,hx]
  have hh s (hs : s ∈ Icc 0 T) := f.strong_bound prod old hL hm hs (budget s hs)
  refine ⟨hM.trans (hL.trans hD),?_,?_,?_⟩
  · intro i hi s hs
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|hi'
    · exact (hm s hs).trans hD
    · exact (old.mass i hi' s hs).trans (hL.trans hD)
  · intro i hi s hs
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|hi'
    · have h := intervalIntegral.integral_nonneg (μ := volume) (f := diss J u i)
        hs.1 (fun _ h => diss_nonneg _ _ _ h.1)
      linarith only [h,hh s hs,hp,hL]
    · exact (old.grad i hi' s hs).trans (hL.trans hD)
  · intro s hs
    have eq : lowerCost J u (j+1) = fun x => lowerCost J u j x+
        (gradSq J u j x+diss J u j x) := by
      funext x
      exact sum_range_succ _ j
    have g := (f.densities j).2.1.intervalIntegrable 0 s (μ := volume)
    have d := (f.densities j).2.2.intervalIntegrable 0 s (μ := volume)
    rw [eq,intervalIntegral.integral_add ((f.cost_cont j).intervalIntegrable _ _) (g.add d)]
    erw [intervalIntegral.integral_add g d]
    linarith only [hh s hs,budget s hs,mul_nonneg hs.1 (grad_nonneg J u j s)]

/-- Universal majorants indexed by the number of controlled derivatives.
The initial bound R is for the squared mass of the unprojected datum. -/
noncomputable def majorant (K R : ℝ) : ℕ → ℝ
  | 0 => 1+R
  | j+1 =>
    let L := majorant K R j + massCap j K (majorant K R j)
    L + strongCap j K L

omit old in
/-- Weighted mass, gradient and integral estimates of every order, with
the same constants for all spatial realizations of the two product laws. -/
theorem regularity {R : ℝ} (init : ‖u₀‖^2 ≤ R) (j : ℕ) (T : ℝ) :
    Bounds J u j T (majorant K R j) ∧ ‖u₀‖^2 ≤ majorant K R j := by
  induction j with
  | zero =>
    have hp := (sq_nonneg _).trans init
    rw [majorant]
    refine ⟨⟨by linarith,fun k hk => by omega,fun k hk => by omega,?_⟩,by linarith⟩
    intro t _
    simp [lowerCost,show 0 ≤ 1+R by linarith]
  | succ j ih =>
    have h := ih.1.one
    rw [majorant]
    refine ⟨f.next_bounds prod ih.1 ih.2,ih.2.trans ?_⟩
    have hp : 0 ≤ majorant K R j := by linarith
    exact le_trans (le_add_of_nonneg_right (by unfold massCap; positivity))
      (le_add_of_nonneg_right (by unfold strongCap; positivity))

end CNSAV.Paper.Flow
