import CNSAV.SmallReference
import CNSAV.EarlyNodal
import CNSAV.PaperTheorem

/-! Uniform bounds away from zero. At a step ending at node n+1 the
only trajectory condition used here is on the two old errors. -/

namespace CNSAV.Paper
open scoped RealInnerProductSpace BigOperators
open DiscreteInitial

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {N n i j cut : ℕ} {t : ℕ → ℝ} {τ α K R C p γ a b ρ δ ε : ℝ}
    {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {Z : Seminorm ℝ V}
    {L D : V →ₗ[ℝ] V} {u₀ z : V} {u : ℝ → V} {U P : ℕ → V} {S : ℕ → ℝ}

/-- Common upper bound on the strong norm of the reference, the
two old velocities, their extrapolation and the reference mean. -/
noncomputable def lateValue (g : Grid N t τ α) (K R a : ℝ) :=
  2*historyFactor g*(1+K*patchCap g K R/Real.sqrt a)

/-- Uniform coefficient for the force in the regularity energy. -/
noncomputable def lateProduct (g : Grid N t τ α) (K R p a : ℝ) :=
  forceCost g K R p*(lateValue g K R a)^2

/-- Bound on the order-p error norm in terms of the square root of
the regularity energy and a reference term. -/
noncomputable def embeddingCost (g : Grid N t τ α) (K R p a : ℝ) :=
  max (K*(max 1 (1/Real.sqrt (a^p)))^(1/p))
    (Real.sqrt (K*(patchCap g K R)^2))

variable (sol : WeightedTrajectory (N+2) cut t 1 γ u₀ J B U P S)
    (init : ‖u₀‖^2 ≤ R) (f : Flow J B u₀ u) (g : Grid N t τ α)
    (v : VelocityEstimates J B Z K) (ha : 0 < a) (hj : 2 ≤ j) (sep : a ≤ t (j-1))
    (sp : Fractional J B Z L D p K)
include sol

/-- Transfer the restart lower bound to a later physical time. -/
theorem separated_time (sep : a ≤ t (j-1)) (lo : j-1 ≤ i) (hi : i ≤ N+2) : a ≤ t i :=
  sep.trans (nodes_mono sol.inc lo hi)

omit sol in
/-- Remove the parabolic gradient weight on a separated time interval. -/
theorem remove_sqrt {x y s : ℝ} (ha : 0 < a) (ht : a ≤ s)
    (hx : 0 ≤ x) (h : Real.sqrt s*x ≤ y) : x ≤ y/Real.sqrt a :=
  (le_div_iff₀ (Real.sqrt_pos.mpr ha)).mpr (by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ht) hx).trans h)

include init f v ha sep

/-- Bound on the reference at every time level starting with the older
of the two restart nodes. -/
theorem reference_separated (lo : j-1 ≤ i) (hi : i ≤ N+2) :
    Z (u (t i)) ≤ K*patchCap g K R/Real.sqrt a := by
  have ht := separated_time sol sep lo hi
  obtain ⟨_,h₁,h₂⟩ := f.patch_cap v.products init g
  exact remove_sqrt ha ht (apply_nonneg _ _) ((v.reference f init (ha.trans_le ht)).2.trans
    (mul_le_mul_of_nonneg_left (h₁.trans h₂) (zero_le_one.trans v.one)))

include hj

/-- No current-node bound is needed to control the two extrapolated
factors or the averaged reference. -/
theorem late_bounds (lo : j ≤ n) (hi : n < N+2)
    (prev : Ready j (fun i => Z (err U (u ∘ t) i)) (n+1)) :
    Z (history t U n) ≤ lateValue g K R a ∧
    Z (meanAt t u n) ≤ lateValue g K R a := by
  let X := K*patchCap g K R/Real.sqrt a
  have hr := g.history_one
  have hF := zero_le_one.trans hr
  have ht := separated_time sol sep (by omega : j-1 ≤ n+1) hi
  have h (i : ℕ) (hl : j-1 ≤ i) (hu : i ≤ n) : Z (U i) ≤ 1+X := by
    have h₁ := prev (by omega) i hl (by omega)
    have h₂ := reference_separated sol init f g v ha sep hl (by omega)
    have h₃ := map_add_le_add Z (U i-u (t i)) (u (t i))
    rw [sub_add_cancel] at h₃
    exact h₃.trans (add_le_add h₁ h₂)
  have d := f.patch v.products init g sol.origin sol.inc cut (hj.trans lo) hi
  have hm : Z (meanAt t u n) ≤ X := remove_sqrt ha ht (apply_nonneg _ _)
    (v.scaled (ha.trans_le ht).le d.mean)
  have hx := (apply_nonneg _ _).trans hm
  constructor
  · exact (g.history_le sol.origin sol.inc (hj.trans lo) hi Z U).trans
      ((mul_le_mul_of_nonneg_left (add_le_add (h n (by omega) le_rfl)
        (h (n-1) (by omega) (by omega))) hF).trans_eq (by unfold lateValue X; ring))
  · exact hm.trans ((le_add_of_nonneg_left zero_le_one).trans
      (le_mul_of_one_le_left (by positivity) (by linarith)))

omit v hj
include sp

/-- Uniform interpolation for the strong norm of the error. The
inverse power of a is the sole cost of unweighting the norm. -/
theorem separated_interpolation (before : j ≤ cut) (lo : j-1 ≤ i) (hi : i ≤ N+2)
    (hC : embeddingCost g K R p a ≤ C) :
    let E := regularityEnergy L p (stageCoeff p K (1/g.nodeRatio)) cut t S U i
    Z (err U (u ∘ t) i) ≤ C*‖err U (u ∘ t) i‖^(1-1/p)*(C+Real.sqrt E)^(1/p) := by
  intro E
  have hd : a ≤ clipped cut t i :=
    separated_time (i := min i cut) sol sep (by omega : j-1 ≤ min i cut) (by omega)
  have ht := separated_time sol sep lo hi
  have hK := zero_le_one.trans sp.one
  have hp := zero_lt_one.trans sp.lower
  have he := sp.toPowerScale.exponent.1
  have hA := (g.local_constants sp.one ((sq_nonneg _).trans init) (p := p)).2.2.2.1
  let F := max 1 (1/Real.sqrt (a^p))
  have hF : 1 ≤ F := le_max_left _ _
  have hf := zero_lt_one.trans_le hF
  obtain ⟨hw,hx⟩ := max_le_iff.mp hC
  have hU : a^p*‖L (U i)‖^2 ≤ E :=
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ha.le hd hp.le) (sq_nonneg _)).trans
      (le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans hA) (by positivity)))
  have hu : ‖L (U i)‖ ≤ F*Real.sqrt E := by
    have h := Real.sqrt_le_sqrt hU
    rw [Real.sqrt_mul (by positivity),Real.sqrt_sq (norm_nonneg _)] at h
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
    rw [one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity),mul_comm]
    exact h
  obtain ⟨_,h₁,h₂⟩ := f.patch_cap sp.toVelocityEstimates.products init g
  have hz := sp.toPowerScale.scaled (ha.trans_le ht)
    ((sp.toVelocityEstimates.reference f init (ha.trans_le ht)).1.mono (h₁.trans h₂))
  have hv : ‖L (u (t i))‖ ≤ F*C := by
    have h := Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow ha.le ht hp.le) (sq_nonneg _)).trans hz)
    rw [Real.sqrt_mul (by positivity),Real.sqrt_sq (norm_nonneg _)] at h
    have hc := (Real.sqrt_nonneg _).trans hx
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) hc)
    rw [one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity),mul_comm]
    exact h.trans hx
  have hvu : ‖L (err U (u ∘ t) i)‖ ≤ F*(C+Real.sqrt E) := by
    rw [err,Function.comp_apply,map_sub]
    exact (norm_sub_le _ _).trans ((add_le_add hu hv).trans_eq (by ring))
  apply (sp.embedding _).trans
  have hc := (Real.sqrt_nonneg _).trans hx
  apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hvu he.le)
    (by positivity : 0 ≤ K*‖err U (u ∘ t) i‖^(1-1/p))).trans
  rw [Real.mul_rpow hf.le (by positivity)]
  exact le_trans (le_of_eq (by unfold F; ring))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw
      (Real.rpow_nonneg (norm_nonneg _) _)) (by positivity))

end CNSAV.Paper
