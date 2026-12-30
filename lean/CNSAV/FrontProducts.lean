import CNSAV.Separated

/-! The error-linear coefficient has a small singular part and a
bounded regular part. The coefficient in the dual test fixes the tolerance
before the time window and the restart are chosen. -/

namespace CNSAV.Paper
open scoped RealInnerProductSpace BigOperators
open DiscreteInitial

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {N n i j cut : ℕ} {t : ℕ → ℝ} {τ α K R C p γ a b ρ δ ε : ℝ}
    {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {Z : Seminorm ℝ V}
    {L D : V →ₗ[ℝ] V} {u₀ z : V} {u : ℝ → V} {U P : ℕ → V} {S : ℕ → ℝ}
open LocalAbsorption LocalLoad

/-- Coefficient for errors at the stage and at the two old velocities. -/
noncomputable def linearCoefficient (g : Grid N t τ α) (Z : Seminorm ℝ V)
    (U : ℕ → V) (u : ℝ → V) (n : ℕ) :=
  Z (history t U n)+historyFactor g*Z (meanAt t u n)

/-- Dual coefficient after accounting for both contributions. -/
noncomputable def dualFactor (g : Grid N t τ α) :=
  dualCost (negativeWeight g) ((4*α-3)/12)*(16*g.nodeRatio*(1+historyFactor g)^2)

/-- Strong norm tolerance fixed by the singular growth budget. -/
noncomputable def tolerance (g : Grid N t τ α) :=
  Real.sqrt (((4*α-3)/12)/dualFactor g)

/-- Regular growth coefficient on the part after the proof cutoff. -/
noncomputable def regularGrowth (g : Grid N t τ α) (K R a : ℝ) :=
  dualFactor g*(lateValue g K R a)^2

/-- Weighted history size in a consistency test, valid also on a
predicted step past the proof cutoff. -/
noncomputable def historyCap (g : Grid N t τ α) (K R a : ℝ) :=
  max (tolerance g) (Real.sqrt (t (N+2))*lateValue g K R a)

/-- Common constant for the initial-interval product estimates. -/
noncomputable def frontCap (g : Grid N t τ α) (K R a : ℝ) :=
  let D := patchCap g K R
  let Y := historyCap g K R a
  max (K*D^2+D) (max (Y*D) (Y*(R+1)))

/-- Positivity and exact normalization of the initial tolerance. -/
theorem Grid.tolerance_spec (g : Grid N t τ α) :
    0 < dualFactor g ∧ 0 < tolerance g ∧ dualFactor g*(tolerance g)^2=(4*α-3)/12 := by
  have hμ : 0 < (4*α-3)/12 := by linarith [g.alphaLower]
  have hn := zero_lt_one.trans_le g.nodeRatio_pos
  have hf := zero_lt_one.trans_le g.history_one
  have hd : 0 < dualFactor g := by unfold dualFactor dualCost; positivity
  refine ⟨hd,Real.sqrt_pos.mpr (by positivity),?_⟩
  rw [tolerance,Real.sq_sqrt (by positivity),mul_div_cancel₀ _ hd.ne']

/-- A bound on the strong coefficient in any nonnegative time scale. -/
theorem linear_bound (g : Grid N t τ α) {x y w s : ℝ}
    (hs : 0 ≤ s) (hx : 0 ≤ x) (hy : 0 ≤ y) (h₁ : s*x ≤ w) (h₂ : s*y ≤ w) :
    s^2*(dualCost (negativeWeight g) ((4*α-3)/12)*(16*g.nodeRatio*(x+historyFactor g*y)^2)) ≤
      dualFactor g*w^2 := by
  have hF := zero_le_one.trans g.history_one
  have hr := zero_le_one.trans g.nodeRatio_pos
  have hμ : 0 < (4*α-3)/12 := by linarith [g.alphaLower]
  have hd : 0 ≤ dualCost (negativeWeight g) ((4*α-3)/12) := by unfold dualCost; positivity
  have hh : s*(x+historyFactor g*y) ≤ (1+historyFactor g)*w := by
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hF]
  have h := pow_le_pow_left₀ (by positivity) hh 2
  unfold dualFactor
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg hd (mul_nonneg
    (by norm_num : (0:ℝ) ≤ 16) hr))]

variable {g : Grid N t τ α} (sol : WeightedTrajectory (N+2) cut t 1 γ u₀ J B U P S)
    (init : ‖u₀‖^2 ≤ R) (f : Flow J B u₀ u) (v : VelocityEstimates J B Z K)
    (ha : 0 < a) (sep : a ≤ t (j-1))
    (w : Window g γ K R p (tolerance g) ρ C b) (hz : SmoothTest J B Z L u₀ z ρ C)
    (e : Early g L Z U j cut p δ (tolerance g)) (ht : t j ≤ b)
include sol init f v

/-- Construct the five initial-interval inequalities from the spatial
products and the reference Taylor estimates. -/
theorem front_products (hγ : 0 ≤ γ) (lo : 2 ≤ n) (hi : n < N+2)
    (hy : Real.sqrt (t (n+1))*Z (history t U n) ≤ historyCap g K R a)
    (hcap : frontCap g K R a ≤ b) :
    FrontInputs J B cut t U (u ∘ t) (meanAt t u) (meanLoad B t u)
      (linearCoefficient g Z U u n) b n := by
  let s := t (n+1)
  let Y := history t U n
  let M := meanAt t u n
  let X := stageValue cut t (u ∘ t) (n+1)
  let A := patchCap g K R
  let W := historyCap g K R a
  let l := (relStep t n)^2
  let ξ := ‖err U (u ∘ t) n‖+‖err U (u ∘ t) (n-1)‖
  have ht := sol.inc n hi
  have hs : 0 < s := (sol.time_nonneg hi.le).trans_lt ht
  have hM : 0 ≤ Z M := apply_nonneg _ _
  have hY : 0 ≤ Z Y := apply_nonneg _ _
  have hF := zero_le_one.trans g.history_one
  have hW : 0 ≤ W := (mul_nonneg (Real.sqrt_nonneg s) hY).trans hy
  have hK := zero_le_one.trans v.one
  have hl : 0 ≤ l := sq_nonneg _
  have hξ : 0 ≤ ξ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hA := (f.patch_cap v.products init g).1
  have h₁ := (f.patch_cap v.products init g).2
  have ha : 0 ≤ A := zero_le_one.trans (hA.trans (h₁.1.trans h₁.2))
  have caps : K*A^2+A ≤ b ∧ W*A ≤ b ∧ W*(R+1) ≤ b :=
    by simpa only [frontCap,max_le_iff] using hcap
  obtain ⟨hc,hw,hr⟩ := caps
  have d := f.patch v.products init g sol.origin sol.inc cut lo hi
  have c := d.consistency v f.cont ht hs
  have hh : Z Y ≤ linearCoefficient g Z U u n := le_add_of_nonneg_right (mul_nonneg hF hM)
  refine ⟨c.1.trans (mul_le_mul_of_nonneg_right hc hl),?_,?_,?_,?_⟩
  · apply (mul_le_mul_of_nonneg_left (v.left Y (X-M)) (Real.sqrt_nonneg s)).trans
    rw [← mul_assoc]
    apply (mul_le_mul hy d.stage.mass (norm_nonneg _) hW).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hw hl
  · intro x hx
    have h := (shift_estimates (shift_positive cut (sol.time_nonneg hi.le) ht) hx).1.mass
    apply (mul_le_mul_of_nonneg_left (v.left Y x) (Real.sqrt_nonneg s)).trans
    rw [← mul_assoc]
    exact (mul_le_mul hy (h.trans (joint_mass sol init hγ hi.le).1) (norm_nonneg _) hW).trans hr
  · exact fun x => (v.left Y x).trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))
  · have hm : Real.sqrt s*Z M ≤ K*A := v.scaled hs.le d.mean
    have h := d.mass_difference g sol.origin sol.inc lo hi U
    have hy' := mul_le_mul_of_nonneg_left (v.right (Y-M) M) (Real.sqrt_nonneg s)
    have h₁ := mul_le_mul_of_nonneg_right h (mul_nonneg (Real.sqrt_nonneg s) hM)
    have h₂ := mul_le_mul_of_nonneg_left hm (mul_nonneg ha hl)
    have h₃ := mul_nonneg (mul_nonneg hY (Real.sqrt_nonneg s)) hξ
    have h₄ := mul_le_mul_of_nonneg_right hc hl
    change Real.sqrt s*negativeNorm J (B (Y-M) M) ≤
      (Z Y+historyFactor g*Z M)*Real.sqrt s*ξ+b*l
    unfold Y M ξ A l s at *
    linarith only [hy',h₁,h₂,h₃,h₄,mul_nonneg ha hl]

include ha sep w hz e ht

/-- The coefficient estimate changes exactly at the proof restart,
while the numerical velocity weight still follows the physical switch. -/
theorem front_growth (lo : 2 ≤ n) (hi : n < cut)
    (prev : Ready j (fun i => Z (err U (u ∘ t) i)) (n+1)) :
    Real.sqrt (t (n+1))*Z (history t U n) ≤ historyCap g K R a ∧
    dualCost (negativeWeight g) ((4*α-3)/12)*(16*g.nodeRatio*(linearCoefficient g Z U u n)^2) ≤
      (4*α-3)/12/t (n+1)+regularGrowth g K R a := by
  have hn := hi.trans_le sol.last
  have hs := (sol.time_nonneg hn.le).trans_lt (sol.inc n hn)
  have hd := g.tolerance_spec
  have hμ : 0 < (4*α-3)/12 := by linarith [g.alphaLower]
  rcases lt_or_ge n j with hl|hl
  · have h₁ := e.history n (by omega) hl
    have h₂ := w.mean hz v f init sol.origin sol.inc lo hn
      ((nodes_mono sol.inc hl (e.before.trans sol.last)).trans ht)
    have h := (linear_bound g (Real.sqrt_nonneg _) (apply_nonneg _ _) (apply_nonneg _ _)
      h₁ h₂).trans_eq hd.2.2
    rw [Real.sq_sqrt hs.le,mul_comm,← le_div_iff₀ hs] at h
    exact ⟨h₁.trans (le_max_left _ _),h.trans (le_add_of_nonneg_right
      (mul_nonneg hd.1.le (sq_nonneg _)))⟩
  obtain ⟨h₁,h₂⟩ := late_bounds sol init f g v ha e.starts sep hl hn prev
  have h := linear_bound g zero_le_one (apply_nonneg _ _) (apply_nonneg _ _)
    ((one_mul _).le.trans h₁) ((one_mul _).le.trans h₂)
  rw [one_pow,one_mul] at h
  exact ⟨(mul_le_mul (Real.sqrt_le_sqrt (nodes_mono sol.inc hn le_rfl)) h₁
    (apply_nonneg _ _) (Real.sqrt_nonneg _)).trans (le_max_right _ _),
    h.trans (le_add_of_nonneg_left (div_nonneg hμ.le hs.le))⟩

end CNSAV.Paper
