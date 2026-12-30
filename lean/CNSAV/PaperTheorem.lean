import CNSAV.Front
import CNSAV.Tail
import CNSAV.ClippedEnergy

/-! Joining the two error equations and closing the positive-time
induction. The mesh and the analytic constants are separate. In particular
the current velocity is never assumed to satisfy the induction conclusion. -/
namespace CNSAV.Paper
open scoped RealInnerProductSpace BigOperators
open LocalAbsorption LocalLoad

/-- Uniform constants in the estimates for a family of triangulations.
The restart node and the last Oseen node can depend on the partition. -/
structure Controls where
  /-- A common upper bound for the spatial and evolution estimates. -/
  R : ℝ
  /-- Bounded part of the coefficient after testing the momentum equation. -/
  b : ℝ
  /-- Lower time bound for both restart nodes. -/
  a : ℝ
  /-- The spatial interpolation order used before and after the restart. -/
  p : ℝ
  /-- Positive analytic bound. -/
  one : 1 ≤ R
  /-- Nonnegative regular growth. -/
  growth : 0 ≤ b
  /-- Restart takes place at positive time. -/
  separated : 0 < a
  /-- Strictly superlinear order gives a positive power in the induction. -/
  exponent : 1 < p

/-- The data for a step ending at m may use the induction bound only
at earlier nodes. No condition is imposed while m is at most j. -/
def Ready (j : ℕ) (size : ℕ → ℝ) (m : ℕ) : Prop :=
  j < m → ∀ i, j-1 ≤ i → i < m → size i ≤ 1

/-- Earlier prefixes use fewer historical bounds. -/
theorem Ready.restrict {j m n : ℕ} {size : ℕ → ℝ} (h : Ready j size m) (hn : n ≤ m) :
    Ready j size n := fun hj i hi hi' => h (hj.trans_le hn) i hi (hi'.trans_le hn)

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {N cut j : ℕ} {t : ℕ → ℝ} {τ α γ : ℝ}
    {u₀ : V} {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {U P ref M F : ℕ → V}
    {S : ℕ → ℝ} {g : Grid N t τ α} {c : Controls}

/-- Analytic inputs on the computed velocity, predictor and scalar.
The higher norm is represented by L. The input estimates concern
separate spatial products, reference consistency, initial bounds and
interpolation. Both time recurrences are derived from the trajectory. -/
structure AnalyticInputs (J : H ≃L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] V)
    (g : Grid N t τ α) (c : Controls) (cut j : ℕ) (u₀ : V) (U ref M F P : ℕ → V)
    (S : ℕ → ℝ) (γ : ℝ) where
  /-- Combined uniform, projected uniform, and gradient norms of a velocity. -/
  strong : V → ℝ
  /-- Linear realization of the norm of order p on the discrete velocity space. -/
  L : V →ₗ[ℝ] V
  /-- Upper limit for the order in the weighted test. -/
  upper : c.p ≤ 3/2
  /-- Coefficient for the stage gradient in the interpolation inequality. -/
  stageFactor : ℝ
  /-- The stage coefficient is nonnegative. -/
  stageNonneg : 0 ≤ stageFactor
  /-- Uniform coefficient in the spatial product bound after the restart. -/
  productFactor : ℝ
  /-- The coefficient bounds a squared norm. -/
  productNonneg : 0 ≤ productFactor
  /-- The regular growth bound covers the product coefficient. -/
  productGrowth : productFactor ≤ c.b
  /-- The constant for the continuation also covers the absorbed product. -/
  productRate : 4*productFactor ≤ c.R

  /-- Coefficient of the convective terms linear in the error. -/
  K : ℕ → ℝ
  /-- There are two positive nodes at the restart. -/
  restart : 2 ≤ j
  /-- The restart is in the Oseen interval. -/
  before : j ≤ cut
  /-- The older of the restart nodes is bounded away from zero. -/
  separation : c.a ≤ t (j-1)
  /-- The finite element reference starts from the same projection. -/
  initial : ref 0=u₀
  /-- Integral means of the semidiscrete solution on the regular steps. -/
  integrated : ∀ n, 2 ≤ n → n < N+2 → Integrated J t ref M F n
  /-- Startup velocity estimates for the two individual solutions. -/
  startup : Startup.Inputs J B t u₀ U ref c.R
  /-- Poincaré's inequality for the discrete dual norm. -/
  poincare : ∀ v, LocalLoad.negativeNorm J v ≤ c.R*‖v‖
  /-- Product estimates and the small initial coefficient. -/
  front : ∀ n, 2 ≤ n → n < cut → Ready j (fun i => strong (err U ref i)) (n+1) →
    FrontInputs J B cut t U ref M F (K n) c.R n ∧
      dualCost (negativeWeight g) ((4*α-3)/12)*(16*g.nodeRatio*(K n)^2) ≤
        (4*α-3)/12/t (n+1)+c.b
  /-- Bounds for loads computed from reference values and old velocities. -/
  tail : ∀ n, cut ≤ n → n < N+2 → Ready j (fun i => strong (err U ref i)) (n+1) →
    TailInputs J B cut t U ref M F c.R n
  /-- The small-time estimate supplies the two numerical restart energies. -/
  highStart : ∀ i, j-1 ≤ i → i ≤ j → regularityEnergy L c.p stageFactor cut t S U i ≤ c.R
  /-- The discrete embedding and interpolation applied to the velocity error. -/
  interpolation : ∀ i, j-1 ≤ i → i ≤ N+2 →
    strong (err U ref i) ≤ c.R*‖err U ref i‖^(1-1/c.p)*
      (c.R+Real.sqrt (regularityEnergy L c.p stageFactor cut t S U i))^(1/c.p)
  /-- The spatial interpolation and dual load estimates at one stage.
  Only the previous velocities are subject to the induction hypothesis. -/
  regularity : ∀ n, j ≤ n → n < N+2 → Ready j (fun i => strong (err U ref i)) (n+1) →
    let q := 1/g.nodeRatio
    let W := stageValue cut t U (n+1)
    let d := clipped cut t (n+1)
    let D := ⟪L (stokesOperator J W),L W⟫
    let Mₚ := highEnergy L c.p cut t U
    0 ≤ D ∧
    (2/q)*d^(c.p-1)*‖L W‖^2 ≤ q/2*d^c.p*D+stageFactor*‖J.symm W‖^2 ∧
    ∃ Fₚ : ℝ, |⟪L (velocityForce B γ t S U P n),L W⟫| ≤ Fₚ*Real.sqrt D ∧
      d^c.p*Fₚ^2 ≤ productFactor*(Mₚ (n+1)+Mₚ n+Mₚ (n-1))

namespace AnalyticInputs

variable (data : AnalyticInputs J B g c cut j u₀ U ref M F P S γ)

/-- Numerical regularity energy used by the continuation, with the
time weight frozen at the last Oseen step. -/
noncomputable def high : ℕ → ℝ :=
  regularityEnergy data.L c.p data.stageFactor cut t S U

/-- Dissipation retained when adding the joint and high-norm tests. -/
noncomputable def spent (i : ℕ) :=
  data.stageFactor*DiscreteInitial.stageCost J cut t U (i-1)

/-- The retained dissipation is nonnegative at each continuation node. -/
theorem spentNonneg (sol : WeightedTrajectory (N+2) cut t 1 γ u₀ J B U P S)
    (i : ℕ) (lo : j < i) (hi : i ≤ N+2) : 0 ≤ data.spent i := by
  exact mul_nonneg data.stageNonneg
    (mul_nonneg (sub_nonneg.mpr (sol.inc (i-1) (by omega)).le) (sq_nonneg _))

/-- Establish the local continuation inequality from the actual SAV step.
In particular no one-step bound on the new velocity is an analytic input. -/
theorem highStep (sol : WeightedTrajectory (N+2) cut t 1 γ u₀ J B U P S)
    (hγ : 0 < γ) (small : 6*c.b*τ ≤ 1/2) (n : ℕ) (lo : j ≤ n) (hi : n < N+2)
    (prev : Ready j (fun i => data.strong (err U ref i)) (n+1)) :
    data.high (n+1)+data.spent (n+1) ≤
      data.high n+c.R*(t (n+1)-t n)*(data.high n+data.high (n-1)) := by
  have hn := data.restart.trans lo
  have hk := sub_nonneg.mpr (sol.inc n hi).le
  have hup : t (n+1)-t n ≤ τ := by simpa [k] using g.maxStep n hi
  have hs : data.productFactor*(t (n+1)-t n) ≤ 1/2 := by
    have h := mul_le_mul data.productGrowth hup hk c.growth
    linarith only [h,small,mul_nonneg c.growth g.tau_pos.le]
  obtain ⟨hD,interp,Fₚ,load,product⟩ := data.regularity n lo hi prev
  have hq : 0 < 1/g.nodeRatio := one_div_pos.mpr (zero_lt_one.trans_le g.nodeRatio_pos)
  have bound := regularity_step sol data.L hn hi hγ.le c.exponent.le data.upper hq
    data.stageNonneg data.productNonneg hs
    (clipped_ratio g sol.origin sol.inc sol.starts hn hi) hD interp load product
  have hE (i : ℕ) (h : i ≤ N+2) : 0 ≤ data.high i :=
    regularity_nonneg sol data.L c.p data.stageNonneg h
  apply bound.trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right data.productRate hk)
    (add_nonneg (hE _ hi.le) (hE _ (by omega))))

end AnalyticInputs

/-- Uniform constant for the two initial values and the regular source. -/
noncomputable def frontStart (g : Grid N t τ α) (c : Controls) (γ : ℝ) (u₀ : V) :=
  Startup.startupFactor g γ u₀ c.R*g.startGrade^4+
    frontCost g γ u₀ c.R*g.grade^4/((4*α-3)/2)

/-- Upper multiplier in the weighted estimate before switching to CN. -/
noncomputable def frontRate (g : Grid N t τ α) (c : Controls) (γ : ℝ) (u₀ : V) :=
  frontStart g c γ u₀*Real.exp (12*c.b*t (N+2))

/-- Uniform coefficient for the squared mass error near the restart. -/
noncomputable def restartRate (g : Grid N t τ α) (c : Controls) (γ : ℝ) (u₀ : V) :=
  frontRate g c γ u₀*(t (N+2))^(4*α-3)/c.a

/-- An upper bound for the joint error plus accumulated dissipation
after switching. It includes the SAV error inherited at the interface. -/
noncomputable def tailRate (g : Grid N t τ α) (c : Controls) (γ : ℝ) (u₀ : V) :=
  (restartRate g c γ u₀+(scalarConstant g γ u₀)^2+1)*Real.exp (2*lateConstant c.R γ*t (N+2))

omit [InnerProductSpace ℝ V] [CompleteSpace V] in
/-- Nonnegativity and the two absorption inequalities for the initial
constant. -/
theorem front_start_bounds (g : Grid N t τ α) (c : Controls) (γ : ℝ) (u₀ : V) :
    0 ≤ Startup.startupFactor g γ u₀ c.R ∧ 0 ≤ frontCost g γ u₀ c.R ∧
    0 ≤ frontStart g c γ u₀ ∧
    Startup.startupFactor g γ u₀ c.R*g.startGrade^4 ≤ frontStart g c γ u₀ ∧
    frontCost g γ u₀ c.R*g.grade^4 ≤ (4*α-3)/2*frontStart g c γ u₀ := by
  have hμ : 0 < (4*α-3)/2 := by linarith [g.alphaLower]
  have ha : 0 ≤ Startup.startupFactor g γ u₀ c.R := by
    have hn := zero_le_one.trans (negativeWeight_one g)
    unfold Startup.startupFactor
    positivity
  have hb : 0 ≤ frontCost g γ u₀ c.R := by
    have hh : 0 < (4*α-3)/12 := by linarith
    unfold frontCost dualCost
    positivity
  unfold frontStart
  refine ⟨ha,hb,by positivity,le_add_of_nonneg_right (by positivity),?_⟩
  rw [mul_add,mul_div_cancel₀ _ hμ.ne']
  exact le_add_of_nonneg_left (by positivity)

variable [FiniteDimensional ℝ V]
    (sol : WeightedTrajectory (N+2) cut t 1 γ u₀ J B U P S)
    (data : AnalyticInputs J B g c cut j u₀ U ref M F P S γ)
    (hγ : 0 < γ) (hT : γ*t (N+2) ≤ 1) (small : 6*c.b*τ ≤ 1/2)

include sol data hγ hT small

/-- The predicted-interval prefix estimate, proved for every admissible
prefix. The strong velocity estimate at the last node is not used. -/
theorem front_prefix {m : ℕ} (hm : m ≤ cut)
    (ready : Ready j (fun i => data.strong (err U ref i)) m)
    {i : ℕ} (hi : 1 ≤ i) (him : i ≤ m) :
    combined J g cut (err U ref) i ≤ frontRate g c γ u₀*τ^4*(t i)^(4*α-3) := by
  have hN := hm.trans sol.last
  have ht (r : ℕ) (hr : 1 ≤ r) (hu : r ≤ m) : 0 < t r := by
    have h := sol.inc 0 (by omega)
    rw [sol.origin] at h
    exact h.trans_le (nodes_mono sol.inc hr (hu.trans hN))
  obtain ⟨h₀,hC,hD,h₁,h₂⟩ := front_start_bounds g c γ u₀
  have hstart (r : ℕ) (hr : 1 ≤ r) (hu : r ≤ 2) (hrm : r ≤ m) :
      combined J g cut (err U ref) r ≤ frontStart g c γ u₀*τ^4*(t r)^(4*α-3) := by
    have est := Startup.estimate g sol hγ.le hT (zero_le_one.trans c.one) data.startup hr hu
    have time := ht r hr hrm
    apply (local_error_startup_budget time le_rfl g.alphaLower.le h₀ (g.startupGrade r hr hu) est).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ (by positivity)) (by positivity)
  have h := graded_prefix (combined J g cut (err U ref)) t g.alphaLower g.alphaUpper.le
    c.growth hC hD h₂ ht (fun r hr => sol.inc r (hr.trans_le hN)) hstart
  have result : combined J g cut (err U ref) i ≤
      (t i)^(4*α-3)*(frontStart g c γ u₀*τ^4*Real.exp (12*c.b*t i)) := by
    apply h _ i hi him
    intro n hn hn'
    have hh := hn'.trans_le hm
    have hstep := g.maxStep n (hh.trans_le sol.last)
    have hgrade := g.upper n (hh.trans_le sol.last)
    simp only [k,Nat.add_sub_cancel] at hstep hgrade
    obtain ⟨products,coefficient⟩ := data.front n hn hh (ready.restrict hn')
    have hb := c.growth
    exact ⟨(mul_le_mul_of_nonneg_left hstep (by positivity)).trans small,hgrade,
      front_step g sol hγ.le hT hn hh hb
        (data.integrated n hn (hh.trans_le sol.last)) products coefficient⟩
  have htime := nodes_mono sol.inc (him.trans hN) le_rfl
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htime
    (show 0 ≤ 12*c.b from mul_nonneg (by norm_num) c.growth))
  have hp := ht i hi him
  apply (result.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
    (by positivity)) (Real.rpow_nonneg hp.le _))).trans_eq
  unfold frontRate
  ring

omit data hγ hT small [FiniteDimensional ℝ V] in
/-- The constants used at positive time are nonnegative. -/
theorem rate_constants (g : Grid N t τ α) (c : Controls) :
    0 ≤ frontRate g c γ u₀ ∧ 0 ≤ restartRate g c γ u₀ ∧ 0 ≤ tailRate g c γ u₀ := by
  have hD := (front_start_bounds g c γ u₀).2.2.1
  have ht := sol.time_nonneg (le_refl (N+2))
  have ha := c.separated
  unfold tailRate restartRate frontRate
  exact ⟨by positivity,by positivity,by positivity⟩

omit hγ hT small [FiniteDimensional ℝ V] in
/-- The two restart nodes and all their successors are separated from zero. -/
theorem after_restart {i : ℕ} (hi : j-1 ≤ i) (hi' : i ≤ N+2) :
    c.a ≤ t i := data.separation.trans (nodes_mono sol.inc hi hi')

/-- Time-weighted mass control gives a uniform second-order estimate at
and after the restart, up to the last predicted node. -/
theorem front_mass {i : ℕ} (hl : j-1 ≤ i) (hi : i ≤ cut)
    (ready : Ready j (fun m => data.strong (err U ref m)) i) :
    ‖err U ref i‖^2 ≤ restartRate g c γ u₀*τ^4 := by
  have hN := hi.trans sol.last
  have htime := after_restart sol data hl hN
  have hp := c.separated.trans_le htime
  have hlo := data.restart
  have h := front_prefix sol data hγ hT small hi ready (by omega : 1 ≤ i) le_rfl
  obtain ⟨h₁,h₂,_⟩ := combined_bounds J g cut (err U ref) sol.origin sol.inc hN
  have h₀ := (rate_constants sol g c).1
  have ht := Real.rpow_le_rpow hp.le (nodes_mono sol.inc hN le_rfl)
    (by linarith [g.alphaLower] : 0 ≤ 4*α-3)
  apply le_of_mul_le_mul_left _ c.separated
  apply ((mul_le_mul_of_nonneg_right htime (sq_nonneg _)).trans
    (h₁.trans (h₂.trans h))).trans
  apply (mul_le_mul_of_nonneg_left ht (mul_nonneg h₀ (by positivity))).trans_eq
  unfold restartRate
  field_simp [c.separated.ne']

/-- The CN comparison starts from the last two predicted velocities and
their actual scalar errors. -/
theorem after_prediction {m : ℕ} (hl : cut ≤ m) (hm : m ≤ N+2)
    (ready : Ready j (fun i => data.strong (err U ref i)) m) :
    tailEnergy cut J t (err U ref) (SAV.error γ t S) τ m ≤ tailRate g c γ u₀*τ^4 := by
  have hR := zero_le_one.trans c.one
  have hL : 0 ≤ lateConstant c.R γ := by unfold lateConstant; positivity
  have hD := (rate_constants sol g c).2.1
  have hh : 0 ≤ restartRate g c γ u₀+(scalarConstant g γ u₀)^2+1 := by positivity
  have hmax (i : ℕ) (hi : i < m) : t (i+1)-t i ≤ τ := g.maxStep i (hi.trans_le hm)
  have hc := sol.starts
  have hj := data.before
  have hstart (i : ℕ) (hi : cut-1 ≤ i) (hi' : i ≤ cut) :
      joint (err U ref) (SAV.error γ t S) i+τ^4 ≤
        (restartRate g c γ u₀+(scalarConstant g γ u₀)^2+1)*τ^4 := by
    have hv := front_mass sol data hγ hT small (by omega : j-1 ≤ i) hi'
      (ready.restrict (by omega))
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have h := scalar_early g sol hγ.le hT (show n < cut by omega)
    have hk := sub_nonneg.mpr (sol.inc n (by omega)).le
    have hs := ((le_add_of_nonneg_right (abs_nonneg _)).trans h).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk (hmax n (by omega)) 2)
        (scalarConstant_nonneg g γ u₀))
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hs 2
    rw [sq_abs] at hsq
    unfold joint
    linarith only [hv,hsq]
  have h : tailEnergy cut J t (err U ref) (SAV.error γ t S) τ m ≤
      (restartRate g c γ u₀+(scalarConstant g γ u₀)^2+1)*τ^4*
        Real.exp (2*lateConstant c.R γ*t m) := by
    refine tail_prefix cut m J t _ _ (by omega) hl hh hL sol.origin
      (fun i hi => sol.inc i (hi.trans_le hm)) hmax hstart ?_
    intro n hn hn'
    have hnN := hn'.trans_le hm
    have ht := (mul_le_mul_of_nonneg_left (nodes_mono sol.inc hnN le_rfl) hγ.le).trans hT
    have hs := tail_step sol hn hnN hγ ht hR (data.integrated n (by omega) hnN)
      (data.tail n hn hnN (ready.restrict hn'))
    exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg hγ.le (sq_nonneg _)))
      (sub_nonneg.mpr (sol.inc n hnN).le))) hs
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (nodes_mono sol.inc hm le_rfl)
    (show 0 ≤ 2*lateConstant c.R γ by positivity))
  exact (h.trans (mul_le_mul_of_nonneg_left he (by positivity))).trans_eq
    (by unfold tailRate; ring)

omit data hγ hT small [FiniteDimensional ℝ V] in
/-- Each late energy term is bounded by the full late energy. -/
theorem tail_parts {m : ℕ} (hm : m ≤ N+2) (e : ℕ → V) (z : ℕ → ℝ) (τ : ℝ) :
    let cost := ∑ i ∈ Finset.Ioc cut m, k t i*‖J.symm (stageValue cut t e i)‖^2
    0 ≤ cost ∧ joint e z m ≤ tailEnergy cut J t e z τ m ∧
      cost ≤ tailEnergy cut J t e z τ m := by
  intro cost
  have hp : 0 ≤ cost := by
    refine Finset.sum_nonneg fun i hi => ?_
    have h := (Finset.mem_Ioc.mp hi).2.trans hm
    exact mul_nonneg (sub_nonneg.mpr (nodes_mono sol.inc (Nat.sub_le i 1) h)) (sq_nonneg _)
  have h₀ : 0 ≤ joint e z m := add_nonneg (sq_nonneg _) (sq_nonneg _)
  change 0 ≤ cost ∧ _ ≤ joint e z m+τ^4+cost ∧ cost ≤ joint e z m+τ^4+cost
  exact ⟨hp,by linarith [show 0 ≤ τ^4 by positivity],le_add_of_nonneg_left (by positivity)⟩

/-- Uniform mass bound at every node considered by the continuation
argument. Its premise includes only earlier extrapolations. -/
theorem mass_if_ready {i : ℕ} (hl : j-1 ≤ i) (hi : i ≤ N+2)
    (ready : Ready j (fun m => data.strong (err U ref m)) i) :
    ‖err U ref i‖ ≤ Real.sqrt (restartRate g c γ u₀+tailRate g c γ u₀)*τ^2 := by
  obtain ⟨_,h₁,h₂⟩ := rate_constants sol g c
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (add_nonneg h₁ h₂)]
  rcases le_total i cut with h | h
  · have h₀ := front_mass sol data hγ hT small hl h ready
    linarith only [h₀,mul_nonneg h₂ (show 0 ≤ τ^4 by positivity)]
  · have h₀ := after_prediction sol data hγ hT small h hi ready
    have hh := (tail_parts sol hi (err U ref) (SAV.error γ t S) τ).2.1.trans h₀
    unfold joint at hh
    linarith only [hh,sq_nonneg (SAV.error γ t S i),mul_nonneg h₁ (show 0 ≤ τ^4 by positivity)]

/-- Upper bound on τ for the interpolation argument, given the analytic
constants, the final time and the norm of the initial velocity. -/
noncomputable def restartThreshold (g : Grid N t τ α) (c : Controls) (γ : ℝ) (u₀ : V) :=
  Continuation.threshold c.p c.R (Real.sqrt (restartRate g c γ u₀+tailRate g c γ u₀))
    c.R c.R c.R (t (N+2))

omit sol data hγ hT small [FiniteDimensional ℝ V] [CompleteSpace V] [InnerProductSpace ℝ V] in
/-- The continuation threshold is strictly positive. -/
theorem threshold_pos (g : Grid N t τ α) (c : Controls) (γ : ℝ) (u₀ : V) :
    0 < restartThreshold g c γ u₀ :=
  (Continuation.close_at_restart (T := t (N+2)) c.exponent
    (zero_le_one.trans c.one) (Real.sqrt_nonneg _)
    (zero_le_one.trans c.one) (zero_le_one.trans c.one) (zero_le_one.trans c.one)).1

/-- Close the high and low estimates in one induction. Both stages of
the scheme use the strong norm only at already established nodes. -/
theorem continuation (hτ : τ ≤ restartThreshold g c γ u₀)
    {i : ℕ} (hi : j-1 ≤ i) (hi' : i ≤ N+2) :
    Continuation.accumulated data.high data.spent j i ≤ c.R*Real.exp (2*c.R*t i) ∧
    ‖err U ref i‖ ≤ Real.sqrt (restartRate g c γ u₀+tailRate g c γ u₀)*τ^2 ∧
    data.strong (err U ref i) ≤ 1 := by
  have hR := zero_le_one.trans c.one
  have hj := data.restart
  have hj' := data.before.trans sol.last
  let L := Real.sqrt (restartRate g c γ u₀+tailRate g c γ u₀)
  have h := (Continuation.close_at_restart (T := t (N+2)) c.exponent hR
    (show 0 ≤ L from Real.sqrt_nonneg _) hR hR hR).2 t data.high data.spent
    (fun i => ‖err U ref i‖) (fun i => data.strong (err U ref i)) j (N+2) τ
    (by omega) hj' g.tau_pos.le hτ (fun n hn => ⟨sol.time_nonneg hn,nodes_mono sol.inc hn le_rfl⟩)
    (fun n hn => (sol.inc n hn).le) (data.spentNonneg sol)
    (fun n lo hi => ⟨data.highStart n lo hi,mass_if_ready sol data hγ hT small lo (hi.trans hj')
      (fun h => False.elim (not_lt_of_ge hi h))⟩)
    (fun n lo hi => ⟨norm_nonneg _,data.interpolation n lo hi⟩)
    (fun n lo hi past =>
      let prev : Ready j (fun n => data.strong (err U ref n)) (n+1) :=
        fun _ r hr hr' => past r hr (by omega)
      ⟨data.highStep sol hγ small n lo hi prev,mass_if_ready sol data hγ hT small (by omega) hi prev⟩)
    i hi hi'
  exact ⟨h.1,h.2.1,h.2.2.2⟩

/-- No history assumption remains once the continuation is closed. -/
theorem histories (hτ : τ ≤ restartThreshold g c γ u₀) {m : ℕ} (hm : m ≤ N+2) :
    Ready j (fun n => data.strong (err U ref n)) m :=
  fun _ _ lo hi => (continuation sol data hγ hT small hτ lo (hi.le.trans hm)).2.2

/-- The constant for the full weighted estimate, including the change
from the joint energy to the negative-norm energy at positive times. -/
noncomputable def timeConstant (g : Grid N t τ α) (c : Controls) (γ : ℝ) (u₀ : V) :=
  frontRate g c γ u₀+((negativeWeight g*c.R^2+2*t (N+2))*tailRate g c γ u₀)/c.a^(4*α-3)

omit data hγ hT small [FiniteDimensional ℝ V] in
/-- The full energy multiplier is at least the one for the initial interval. -/
theorem timeConstant_lower (g : Grid N t τ α) (c : Controls) :
    frontRate g c γ u₀ ≤ timeConstant g c γ u₀ := by
  have ht := sol.time_nonneg (le_refl (N+2))
  have hv := (rate_constants sol g c).2.2
  have hn := zero_le_one.trans (negativeWeight_one g)
  have ha := c.separated
  exact le_add_of_nonneg_right (by positivity)

omit sol data hγ hT small [FiniteDimensional ℝ V] [CompleteSpace H] [CompleteSpace V] in
private theorem cost_split (t : ℕ → ℝ) (e : ℕ → V) (J : H ≃L[ℝ] V)
    (cut m : ℕ) (hcm : cut ≤ m) {T D : ℝ}
    (inc : ∀ i < m, t i < t (i+1)) (ht : ∀ i ≤ m, t i ≤ T)
    (mass : ∀ i, cut < i → i ≤ m → ‖e i‖^2 ≤ D) :
    (∑ i ∈ Finset.range m, expenditure cut J t e (i+1)) ≤
      (∑ i ∈ Finset.range cut, expenditure cut J t e (i+1)) +
        (t m-t cut)*D/4+T/4*∑ i ∈ Finset.Ioc cut m, k t i*‖J.symm (stageValue cut t e i)‖^2 := by
  induction m, hcm using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have prev := ih (fun i hi => inc i (by omega)) (fun i hi => ht i (by omega))
      (fun i h h' => mass i h (by omega))
    have hk : 0 ≤ k t (n+1) := sub_nonneg.mpr (inc n (Nat.lt_succ_self _)).le
    have h₁ := mul_le_mul_of_nonneg_left (mass (n+1) (Nat.lt_succ_of_le hn) le_rfl) hk
    have h₂ := mul_le_mul_of_nonneg_left (ht (n+1) le_rfl)
      (mul_nonneg hk (sq_nonneg ‖J.symm (stageValue cut t e (n+1))‖))
    rw [Finset.sum_range_succ,Finset.sum_Ioc_succ_top hn,expenditure,gradientBudget]
    have h₃ : k t (n+1)*D=(t (n+1)-t n)*D := rfl
    linarith only [prev,h₁,h₂,h₃]

/-- The weighted velocity error, including all gradients and nodal masses,
holds at every node of the entire mesh with the real SAV trajectory. -/
theorem nonlinear_convergence (hτ : τ ≤ restartThreshold g c γ u₀)
    {m : ℕ} (hm : 1 ≤ m) (hN : m ≤ N+2) :
    combined J g cut (err U ref) m ≤ timeConstant g c γ u₀*τ^4*(t m)^(4*α-3) := by
  have ready := histories sol data hγ hT small hτ hN
  have ht := sol.time_nonneg hN
  have hfr := (rate_constants sol g c).1
  have hv := (rate_constants sol g c).2.2
  have hn := zero_le_one.trans (negativeWeight_one g)
  have hμ : 0 ≤ 4*α-3 := by linarith [g.alphaLower]
  rcases le_total m cut with early | late
  · exact (front_prefix sol data hγ hT small early ready hm le_rfl).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (timeConstant_lower sol g c)
        (by positivity)) (Real.rpow_nonneg ht _))
  let e := err U ref
  let z := SAV.error γ t S
  let T := t (N+2)
  let D := tailRate g c γ u₀*τ^4
  have hT₀ : 0 ≤ T := sol.time_nonneg le_rfl
  have hD : 0 ≤ D := by unfold D; positivity
  have hu (i : ℕ) (hi : cut ≤ i) (him : i ≤ m) : ‖e i‖^2 ≤ D := by
    have h := after_prediction sol data hγ hT small hi (him.trans hN) (ready.restrict him)
    exact (le_add_of_nonneg_right (sq_nonneg (z i))).trans
      ((tail_parts sol (him.trans hN) e z τ).2.1.trans h)
  have hc := sol.time_nonneg sol.last
  have htime := nodes_mono sol.inc hN le_rfl
  have hspent := cost_split t e J cut m late (fun i hi => sol.inc i (hi.trans_le hN))
    (fun i hi => nodes_mono sol.inc (hi.trans hN) le_rfl) (fun i hi => hu i hi.le)
  have htail := after_prediction sol data hγ hT small late hN ready
  have hgrad := (tail_parts sol hN e z τ).2.2.trans htail
  have hp := pow_le_pow_left₀ (show 0 ≤ negativeNorm J (e m) from norm_nonneg _) (data.poincare (e m)) 2
  rw [mul_pow] at hp
  have he : energy J g e m ≤ (negativeWeight g*c.R^2+T)*D := by
    rw [energy,TimeWeightedEnergy.energy,TimeWeightedEnergy.negSq,
      inverse_identity J (stokes J) (stokes_apply J),← negativeNorm_sq,add_mul,mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (hp.trans (mul_le_mul_of_nonneg_left (hu m late le_rfl) (sq_nonneg _))) hn)
      (mul_le_mul htime (hu m late le_rfl) (sq_nonneg _) hT₀)
  have hj := sol.starts
  have ha := after_restart sol data ((Nat.sub_le j 1).trans (data.before.trans late)) hN
  have hfront := front_prefix sol data hγ hT small le_rfl (ready.restrict late)
    (by omega : 1 ≤ cut) le_rfl
  have hf := hfront.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hc (nodes_mono sol.inc late hN) hμ) (mul_nonneg hfr (by positivity)))
  have hcp := (combined_bounds J g cut e sol.origin sol.inc sol.last).1
  have hce := (mul_nonneg hc (sq_nonneg _)).trans hcp
  have htime' : t m-t cut ≤ T := (sub_le_self _ hc).trans htime
  have h₁ := mul_le_mul_of_nonneg_right htime' hD
  have h₂ := mul_le_mul_of_nonneg_left hgrad (show 0 ≤ T/4 by positivity)
  have h₃ : combined J g cut e m ≤ frontRate g c γ u₀*τ^4*(t m)^(4*α-3)+
      (negativeWeight g*c.R^2+2*T)*D := by
    change combined J g cut e cut ≤ _ at hf
    unfold combined at hf ⊢
    dsimp only [D] at h₁ he hspent ⊢
    linarith only [he,hspent,h₁,h₂,hf,hce,mul_nonneg hT₀ (mul_nonneg hv (show 0 ≤ τ^4 by positivity))]
  refine h₃.trans ?_
  have hlow := Real.rpow_le_rpow c.separated.le ha hμ
  have hpos := Real.rpow_pos_of_pos c.separated (4*α-3)
  have hg := mul_le_mul_of_nonneg_left hlow
    (show 0 ≤ ((negativeWeight g*c.R^2+2*T)*tailRate g c γ u₀)/c.a^(4*α-3)*τ^4 by positivity)
  unfold timeConstant
  conv_rhs => rw [add_mul,add_mul]
  refine add_le_add le_rfl (le_trans ?_ hg)
  unfold D
  exact le_of_eq (by field_simp)

end CNSAV.Paper
