import CNSAV.History
import CNSAV.PowerScale

/-! Construct the inputs to the direct gradient test. They use only
the spatial inequalities, the Galerkin curve and already available
weighted bounds on the computed velocities. -/

namespace CNSAV.Paper
open Set

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {N n cut : ℕ} {t : ℕ → ℝ} {τ α K R a C Y p γ : ℝ}
    {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {Z : Seminorm ℝ V}
    {L D : V →ₗ[ℝ] V} {u₀ : V} {u : ℝ → V} {U P : ℕ → V} {S : ℕ → ℝ}

/-- Compare the current right node with either of the two clipped left
nodes using the positive lower bound a at the cut. -/
noncomputable def clippedFactor (g : Grid N t τ α) (a : ℝ) := max g.nodeRatio (t (N+2)/a)

/-- Both historical weights on an actual regular patch. -/
theorem Grid.two_clipped (g : Grid N t τ α) (zero : t 0=0)
    (inc : ∀ i < N+2, t i < t (i+1)) (ha : 0 < a) (hc : a ≤ t cut)
    (lo : 2 ≤ n) (hi : n < N+2) :
    t (n+1) ≤ clippedFactor g a*clipped cut t n ∧
    t (n+1) ≤ clippedFactor g a*clipped cut t (n-1) := by
  obtain ⟨hp,ht,hc₁,_⟩ := g.patch_geometry zero inc lo hi
  have hb := hp.trans (ht.trans (inc n hi))
  have h (m) (hm : n-1 ≤ m) (hm' : m ≤ n) :
      t (n+1) ≤ clippedFactor g a*clipped cut t m := by
    unfold clipped clippedFactor
    rcases le_total m cut with he|he
    · rw [min_eq_left he]
      exact hc₁.trans (mul_le_mul (le_max_left _ _) (nodes_mono inc hm (by omega))
        hp.le ((zero_le_one.trans g.nodeRatio_pos).trans (le_max_left _ _)))
    · rw [min_eq_right he]
      have hT := nodes_mono inc hi le_rfl
      apply hT.trans
      have h := mul_le_mul (le_max_right g.nodeRatio (t (N+2)/a)) hc ha.le
        ((zero_le_one.trans g.nodeRatio_pos).trans (le_max_left _ _))
      rwa [div_mul_cancel₀ _ ha.ne'] at h
  exact ⟨h _ (Nat.sub_le _ _) le_rfl,h _ le_rfl (Nat.sub_le _ _)⟩

/-- One mass product in the right-endpoint scaling. -/
theorem VelocityEstimates.transport_bound (sp : VelocityEstimates J B Z K)
    {x v : V} {b : ℝ} (hb : 0 < b) (hx : Real.sqrt b*Z x ≤ Y) :
    b^2*‖B x v‖^2 ≤ Y^2*(b*‖J.symm v‖^2) := by
  have h := mul_le_mul_of_nonneg_right hx
    (mul_nonneg (Real.sqrt_nonneg b) (norm_nonneg (J.symm v)))
  rw [mul_mul_mul_comm,Real.mul_self_sqrt hb.le] at h
  have hl := (mul_le_mul_of_nonneg_left (sp.mass x v) hb.le).trans h
  simpa only [mul_pow,Real.sq_sqrt hb.le] using
    pow_le_pow_left₀ (mul_nonneg hb.le (norm_nonneg _)) hl 2

/-- Products where neither factor is an unknown error. -/
theorem VelocityEstimates.double_bound (sp : VelocityEstimates J B Z K)
    {x v : V} {b : ℝ} (hb : 0 < b) (hx : Real.sqrt b*Z x ≤ Y)
    (hv : Real.sqrt b*‖J.symm v‖ ≤ Y) :
    b^2*‖B x v‖^2 ≤ Y^4 := by
  have h := pow_le_pow_left₀ (by positivity) hv 2
  rw [mul_pow,Real.sq_sqrt hb.le] at h
  exact (sp.transport_bound hb hx).trans
    ((mul_le_mul_of_nonneg_left h (sq_nonneg Y)).trans_eq (by ring))

/-- The transported stage is decomposed before applying the gradient
estimate. The comparison uses the exact same integral mean as the ODE. -/
theorem Patch.transported (d : Patch J u t cut n C) (sp : VelocityEstimates J B Z K)
    (U : ℕ → V) (hb : 0 < t (n+1))
    (hy : Real.sqrt (t (n+1))*Z (history t U n) ≤ Y) :
    (t (n+1))^2*‖B (history t U n) (stageValue cut t U (n+1)-meanAt t u n)‖^2 ≤
      2*Y^2*(1+C^2)*(t (n+1)*‖J.symm (stageValue cut t (err U (u ∘ t)) (n+1))‖^2+
        ((relStep t n)^2)^2) := by
  let W := stageValue cut t (err U (u ∘ t)) (n+1)
  let X := stageValue cut t (u ∘ t) (n+1)-meanAt t u n
  have eq : stageValue cut t U (n+1)-meanAt t u n = W+X := by
    unfold W X
    rw [stage_sub,sub_add_sub_cancel]
  have h := pow_le_pow_left₀ (by positivity) d.stage.grad 2
  rw [mul_pow,Real.sq_sqrt hb.le,mul_pow] at h
  change t (n+1)*‖J.symm X‖^2 ≤ _ at h
  apply (sp.transport_bound hb hy).trans
  rw [eq,map_add]
  let b := t (n+1)
  have he : b*‖J.symm W+J.symm X‖^2 ≤
      2*(1+C^2)*(b*‖J.symm W‖^2+((relStep t n)^2)^2) := by
    have hg := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (J.symm W) (J.symm X)) 2
    have h₁ := mul_le_mul_of_nonneg_left hg hb.le
    have h₂ := mul_nonneg hb.le (sq_nonneg (‖J.symm W‖-‖J.symm X‖))
    unfold b
    linarith only [h,h₁,h₂,sq_nonneg ((relStep t n)^2),
      mul_nonneg (sq_nonneg C) (mul_nonneg hb.le (sq_nonneg ‖J.symm W‖))]
  exact (mul_le_mul_of_nonneg_left he (sq_nonneg Y)).trans_eq (by unfold W b; ring)

/-- Uniform coefficient for all the terms of GradientInputs except the
Young constant, which must be chosen afterwards. -/
noncomputable def gradientCap (g : Grid N t τ α) (K R Y a : ℝ) :=
  let C := patchCap g K R
  let H := historyCost g C (clippedFactor g a)
  max (max (max 1 C) (max ((K*C^2)^2) (historyCost g C 1)))
    (max (max H (2*Y^2*(1+C^2))) (max (Y^4) (Y^2*H*(1+1/a))))

variable (sol : WeightedTrajectory (N+2) cut t 1 γ u₀ J B U P S)
    (f : Flow J B u₀ u) (sp : Fractional J B Z L D p K) (init : ‖u₀‖^2 ≤ R)
    (g : Grid N t τ α)
include sol f sp init

/-- Unscaled derivatives of the actual Stokes curve on every regular step. -/
theorem Flow.stokes_patch (lo : 2 ≤ n) (hi : n < N+2) {x : ℝ}
    (hx : x ∈ Icc (t n) (t (n+1))) :
    let A := stokesOperator J
    let V₁ s := A (iteratedDeriv 1 u s)
    let V₂ s := A (iteratedDeriv 2 u s)
    HasDerivAt (fun s => A (u s)) (V₁ x) x ∧ HasDerivAt V₁ (V₂ x) x ∧
    ‖V₁ x‖ ≤ patchCap g K R/(t (n+1))^2 ∧ ‖V₂ x‖ ≤ patchCap g K R/(t (n+1))^3 := by
  intro A V₁ V₂
  have prod := sp.toVelocityEstimates.products
  have ht := (sol.time_nonneg hi.le).trans_lt (sol.inc n hi)
  obtain ⟨hp,ha,cmp,_⟩ := g.patch_geometry sol.origin sol.inc lo hi
  have hs := hp.trans (ha.trans_le hx.1)
  have hr := cmp.trans (mul_le_mul_of_nonneg_left (ha.le.trans hx.1)
    (zero_le_one.trans g.nodeRatio_pos))
  have hcap := (f.patch_cap prod init g).2.2
  have h (k : ℕ) (hk : k ≤ 2) : ‖A (iteratedDeriv k u x)‖ ≤ patchCap g K R/(t (n+1))^(k+1) := by
    have hw := (f.scaled_derivative prod init hk hs ht g.nodeRatio_pos hr).image
    have h' := (le_div_iff₀ (pow_pos ht k)).mp hw
    rw [le_div_iff₀ (pow_pos ht _),pow_succ]
    unfold A
    linarith only [h',hcap]
  have der k : HasDerivAt (fun s => A (iteratedDeriv k u s))
      (A (iteratedDeriv (k+1) u x)) x := by
    simpa using (hasDerivAt_const x A).clm_apply (f.derivative k x)
  exact ⟨by simpa [V₁] using der 0,der 1,h 1 (by decide),h 2 le_rfl⟩


/-- The old-node bounds needed to assemble the gradient inputs. Both
weights use the new time. This follows from the nodal bound by grading. -/
def PriorBounds (Z : Seminorm ℝ V) (t : ℕ → ℝ) (U : ℕ → V) (N : ℕ) (Y : ℝ) : Prop :=
  ∀ n, 2 ≤ n → n < N+2 →
    Real.sqrt (t (n+1))*Z (history t U n) ≤ Y ∧ Real.sqrt (t (n+1))*Z (U n) ≤ Y

/-- Explicit order of the two choices in the direct gradient test. -/
noncomputable def transportCost (g : Grid N t τ α) (p K R Y a : ℝ) :=
  youngCoeff (p-1) (K^2*(patchCap g K R)^2) ((4*α-3)/(32*gradientCap g K R Y a))

omit f sp init in
/-- Uniform nodal estimates suffice for both prior bounds, at all mesh ratios. -/
theorem prior_of_nodes (g : Grid N t τ α) (Z : Seminorm ℝ V)
    (h : ∀ i, 1 ≤ i → i ≤ N+2 → Real.sqrt (t i)*Z (U i) ≤ C) :
    PriorBounds Z t U N (2*historyFactor g*Real.sqrt g.nodeRatio*C) := by
  intro n lo hi
  obtain ⟨hp,ht,h₀,_⟩ := g.patch_geometry sol.origin sol.inc lo hi
  have h₁ := sol.time_nonneg hi.le
  have hR := zero_le_one.trans g.nodeRatio_pos
  have ha (i : ℕ) (hl : n-1 ≤ i) (hu : i ≤ n) :
      Real.sqrt (t (n+1))*Z (U i) ≤ Real.sqrt g.nodeRatio*C := by
    have hb := h₀.trans (mul_le_mul_of_nonneg_left (nodes_mono sol.inc hl (by omega)) hR)
    have hw := Real.sqrt_le_sqrt hb
    rw [Real.sqrt_mul hR] at hw
    apply (mul_le_mul_of_nonneg_right hw (apply_nonneg Z (U i))).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h i (by omega) (by omega)) (Real.sqrt_nonneg _)
  have hu := ha n (by omega) le_rfl
  have hv := ha (n-1) le_rfl (by omega)
  have hF : 1 ≤ historyFactor g := le_add_of_nonneg_right (zero_le_one.trans g.stepRatio_pos)
  have hr : 0 ≤ Real.sqrt g.nodeRatio*C := (mul_nonneg (Real.sqrt_nonneg _)
    (apply_nonneg _ _)).trans hu
  refine ⟨?_,hu.trans ?_⟩
  · have he := mul_le_mul_of_nonneg_left (g.history_le sol.origin sol.inc lo hi Z U)
      (Real.sqrt_nonneg (t (n+1)))
    linarith only [he,mul_le_mul_of_nonneg_left (add_le_add hu hv) (zero_le_one.trans hF)]
  · rw [mul_assoc _ (Real.sqrt _) C]
    exact le_mul_of_one_le_left hr (by linarith)

/-- Construct every field of GradientInputs using the original trajectory
and the Galerkin flow. In particular, neither an estimate on the residual
nor a current error bound enters the construction. -/
noncomputable def gradientInputsOfFlow (ha : 0 < a) (hc : a ≤ t cut)
    (prior : PriorBounds Z t U N Y) :
    GradientInputs J B g cut U (u ∘ t) (meanAt t u) (meanLoad B t u) := by
  let C := patchCap g K R
  let H := historyCost g C (clippedFactor g a)
  let Q := gradientCap g K R Y a
  have coeff : ((1 ≤ Q ∧ C ≤ Q) ∧ (K*C^2)^2 ≤ Q ∧ historyCost g C 1 ≤ Q) ∧
      (H ≤ Q ∧ 2*Y^2*(1+C^2) ≤ Q) ∧ Y^4 ≤ Q ∧ Y^2*H*(1+1/a) ≤ Q := by
    simpa only [gradientCap,max_le_iff] using (show gradientCap g K R Y a ≤ Q from le_rfl)
  have hq := coeff.1.1.1
  have hC := coeff.1.1.2
  have hcov := coeff.1.2.1
  have hm := coeff.1.2.2
  have hg := coeff.2.1.1
  have hp := coeff.2.1.2
  have hy := coeff.2.2.1
  have hl := coeff.2.2.2
  have hQ := zero_lt_one.trans_le hq
  have hδ : 0 < (4*α-3)/(32*Q) := div_pos (by linarith [g.alphaLower]) (by positivity)
  have patch (j : ℕ) (hj : j < N) : Patch J u t cut (j+2) C :=
    f.patch sp.toVelocityEstimates.products init g sol.origin sol.inc cut (by omega) (by omega)
  have time (j : ℕ) (hj : j < N) : 0 < t (j+3) :=
    (sol.time_nonneg (by omega : j+2 ≤ N+2)).trans_lt (sol.inc (j+2) (by omega))
  have grad (j : ℕ) (hj : j < N) :
      t (j+3)*‖J.symm (history t U (j+2)-meanAt t u (j+2))‖^2 ≤
        H*((residualSize t j)^2+pastGrad cut J t (err U (u ∘ t)) (j+2)/t (j+3)) := by
    have clip := g.two_clipped sol.origin sol.inc ha hc (by omega : 2 ≤ j+2) (by omega)
    exact (patch j hj).gradient_history g sol.origin sol.inc (by omega) (by omega) U clip.1 clip.2
  have hG (j) : 0 ≤ pastGrad cut J t (err U (u ∘ t)) (j+2) := by
    unfold pastGrad gradEnergy
    positivity
  refine {
    R := Q
    D := transportCost g p K R Y a
    curve := fun x => stokesOperator J (u x)
    first := fun x => stokesOperator J (iteratedDeriv 1 u x)
    second := fun x => stokesOperator J (iteratedDeriv 2 u x)
    one := hq
    positive := ?_
    samples := fun _ _ _ => rfl
    means := fun j hj => meanAt_map _ f.cont (sol.inc (j+2) (by omega))
    smooth := ?_
    covariance := ?_
    massHistory := ?_
    gradHistory := ?_
    advect := ?_
    predicted := ?_
    extrapolated := ?_ }
  · change 0 ≤ youngCoeff _ _ ((4*α-3)/(32*Q))
    unfold youngCoeff
    positivity
  · intro j hj x hx
    have ht := time j hj
    obtain ⟨d₁,d₂,b₁,b₂⟩ := f.stokes_patch sol sp init g (by omega : 2 ≤ j+2) (by omega) hx
    exact ⟨d₁,d₂,b₁.trans (div_le_div_of_nonneg_right hC (sq_nonneg _)),
      b₂.trans (div_le_div_of_nonneg_right hC (by positivity))⟩
  · intro j hj
    have ht := time j hj
    have hw := ((patch j hj).covariance sp.toVelocityEstimates f.cont (sol.inc _ (by omega)) ht).2
    have h := pow_le_pow_left₀ (by positivity) hw 2
    rw [mul_pow,mul_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_right hcov (sq_nonneg _))
  · intro j hj
    apply ((patch j hj).mass_history g sol.origin sol.inc (by omega) (by omega) U).trans
    exact mul_le_mul_of_nonneg_right hm (by unfold pastMass; positivity)
  · intro j hj
    exact (grad j hj).trans (mul_le_mul_of_nonneg_right hg
      (add_nonneg (sq_nonneg _) (div_nonneg (hG j) (time j hj).le)))
  · intro j hj v
    exact sp.transport_test (time j hj) (patch j hj).mean hδ v
  · intro j hj early
    have ht := time j hj
    have hist := prior (j+2) (by omega) (by omega)
    constructor
    · apply ((patch j hj).transported sp.toVelocityEstimates U ht hist.1).trans
      exact mul_le_mul_of_nonneg_right hp (add_nonneg (mul_nonneg ht.le (sq_nonneg _)) (sq_nonneg _))
    · intro v hv
      have hθ := (weights_bounds cut (sol.time_nonneg (by omega : j+2 ≤ N+2))
        (sol.inc _ (by omega))).1.1
      have hk : 0 < k t (j+3) := sub_pos.mpr (sol.inc (j+2) (by omega))
      have con := (shift_estimates (mul_pos (by linarith only [hθ]) hk) hv).2
      exact (sp.toVelocityEstimates.double_bound ht hist.1
        ((mul_le_mul_of_nonneg_left (con.trans (sp.grad _)) (Real.sqrt_nonneg _)).trans hist.2)).trans hy
  · intro j hj late
    have ht := time j hj
    have hist := (prior (j+2) (by omega) (by omega)).1
    have sep := hc.trans (nodes_mono sol.inc (by omega : cut ≤ j+3) (by omega))
    constructor
    · apply (sp.toVelocityEstimates.transport_bound ht hist).trans
      apply (mul_le_mul_of_nonneg_left (grad j hj) (sq_nonneg Y)).trans
      have ratio := one_div_le_one_div_of_le ha sep
      have hcoef : 0 ≤ Y^2*H := by unfold H historyCost; positivity
      have hx := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ratio (hG j)) hcoef
      apply le_trans _ (mul_le_mul_of_nonneg_right hl (add_nonneg (sq_nonneg _) (hG j)))
      rw [div_eq_mul_one_div]
      have h₁ := mul_nonneg hcoef (hG j)
      have h₂ := mul_nonneg hcoef (mul_nonneg (one_div_nonneg.mpr ha.le) (sq_nonneg (residualSize t j)))
      linarith only [h₁,h₂,hx]
    · exact (sp.toVelocityEstimates.double_bound ht hist
        ((mul_le_mul_of_nonneg_left (sp.grad _) (Real.sqrt_nonneg _)).trans hist)).trans hy

end CNSAV.Paper
