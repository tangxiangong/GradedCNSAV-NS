import CNSAV.TimeWeightedEnergy
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Young inequalities and the one-step absorption for the combined error test. -/
namespace CNSAV.LocalAbsorption

open scoped RealInnerProductSpace
open TimeWeightedEnergy
section Stage

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The squared negative norm is convex along the regular stage. -/
theorem stage_neg_sq_le (A : V ≃ₗ[ℝ] V) (symm : ∀ u v, ⟪A u,v⟫ = ⟪u,A v⟫)
    (pos : ∀ u, 0 ≤ ⟪A u,u⟫) {s t : ℝ} (hs : 0 < s) (hst : s < t) (u v : V) :
    negSq A (timeStage s t u v) ≤ negSq A u+negSq A v := by
  have ht := hs.trans hst
  have hst₀ : 0 < t+s := by positivity
  have pse (x : V) : 0 ≤ negSq A x := by
    simpa only [negSq, A.apply_symm_apply] using pos (A.symm x)
  have invSym : ⟪v,A.symm u⟫ = ⟪u,A.symm v⟫ := by
    calc
      _ = ⟪A.symm v,u⟫ := by simpa using symm (A.symm v) (A.symm u)
      _ = _ := real_inner_comm _ _
  have balance :
      negSq A (timeStage s t u v) =
        t/(t+s)*negSq A u + s/(t+s)*negSq A v - (t*s/(t+s)^2)*negSq A (u-v) := by
    simp only [timeStage, negSq, map_add, map_sub, map_smul, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, invSym]
    field_simp [hst₀.ne']
    ring
  rw [balance]
  apply (sub_le_self _ (mul_nonneg (by positivity) (pse _))).trans
  exact add_le_add
    (mul_le_of_le_one_left (pse u) ((div_le_one hst₀).2 (by linarith)))
    (mul_le_of_le_one_left (pse v) ((div_le_one hst₀).2 (by linarith)))

/-- The stage mass square is bounded by the sum of the two adjacent nodal masses. -/
theorem stage_mass_sq_le {s t : ℝ} (hs : 0 < s) (hst : s < t) (u v : V) :
    ‖timeStage s t u v‖^2 ≤ ‖u‖^2+‖v‖^2 := by
  let A := LinearEquiv.refl ℝ V
  have symm (x y : V) : ⟪A x,y⟫ = ⟪x,A y⟫ := rfl
  have pos (x : V) : 0 ≤ ⟪A x,x⟫ := by
    change 0 ≤ ⟪x,x⟫
    exact real_inner_self_nonneg
  simpa only [A, negSq, LinearEquiv.refl_symm, LinearEquiv.refl_apply,
    real_inner_self_eq_norm_sq] using stage_neg_sq_le A symm pos hs hst u v

/-- The negative norm of the tested stage is controlled by the two
endpoint energies with the same negative-norm coefficient `C₀`. -/
theorem stage_neg_sq_energy (A : V ≃ₗ[ℝ] V) (symm : ∀ u v, ⟪A u,v⟫ = ⟪u,A v⟫)
    (pos : ∀ u, 0 ≤ ⟪A u,u⟫) {s t C₀ : ℝ}
    (hs : 0 < s) (hst : s < t) (hC₀ : 0 ≤ C₀) (u v : V) :
    C₀*negSq A (timeStage s t u v) ≤ energy A C₀ t u+energy A C₀ s v := by
  have ht := hs.trans hst
  have h := mul_le_mul_of_nonneg_left (stage_neg_sq_le A symm pos hs hst u v) hC₀
  simp only [mul_add] at h
  dsimp only [energy]
  linarith only [h, mul_nonneg ht.le (sq_nonneg ‖u‖), mul_nonneg hs.le (sq_nonneg ‖v‖)]

/-- The exact dissipation of the combined test bounds the current nodal
mass and the weighted stiffness of the stage. -/
theorem stage_dissipation_lower (A : V ≃ₗ[ℝ] V) (pos : ∀ u, 0 ≤ ⟪A u,u⟫)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (u v : V) :
    (t-s)*‖u‖^2/2 + (t-s)*t*⟪A (timeStage s t u v),timeStage s t u v⟫ ≤
      dissipation A s t u v := by
  have ht := hs.trans hst
  have hk : 0 ≤ t-s := sub_nonneg.mpr hst.le
  have hr : 1 ≤ t/s := (le_div_iff₀ hs).2 (by simpa using hst.le)
  have hn := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sq_nonneg ‖u‖) hr)
    (show 0 ≤ (t-s)/2 by positivity)
  have hx : 0 ≤ (t-s)/2*((s/t)*‖v‖^2) := by positivity
  have hg : 0 ≤ ⟪A (timeStage s t u v),timeStage s t u v⟫ := pos _
  have hd : 0 ≤ (t-s)*s*⟪A (timeStage s t u v),timeStage s t u v⟫ := by positivity
  dsimp only [dissipation]
  linarith only [hn,hx,hd]

end Stage

/-- The stage and two history masses give a square bound for the combined defect. -/
theorem history_square {w u v z l : ℝ} (stage : w^2 ≤ u^2+v^2) :
    (w+v+z+l)^2 ≤ 8*(u^2+v^2+z^2+l^2) := by
  have add_sq (a b : ℝ) : (a+b)^2 ≤ 2*(a^2+b^2) := by nlinarith only [sq_nonneg (a-b)]
  nlinarith only [add_sq (w+v) (z+l), add_sq w v, add_sq z l, stage, sq_nonneg u,
    sq_nonneg z, sq_nonneg l]

/-- Cost of estimating both contributions by the same negative norm. -/
noncomputable def dualCost (C δ : ℝ) := C^2/δ+2

/-- Young's inequality with the two complementary time weights. -/
theorem dual_test_young {t δ C n g f : ℝ} (ht : 0 < t) (hδ : 0 < δ) :
    2*f*(C*n+t*g) ≤ δ/t*n^2+t/2*g^2+dualCost C δ*t*f^2 := by
  have h₁ : 2*f*C*n ≤ δ/t*n^2+C^2/δ*t*f^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < t*δ by positivity)
    field_simp
    nlinarith only [sq_nonneg (δ*n-t*C*f)]
  have h₂ := mul_nonneg ht.le (sq_nonneg (g-2*f))
  unfold dualCost
  linarith only [h₁,h₂]

/-- At three consecutive times the mass history and the current stage
are bounded by the sum of the three weighted energies. -/
theorem three_node_mass {w u v z r s t M E E₁ E₂ : ℝ} (ht : 0 ≤ t) (hM : 1 ≤ M)
    (hs : t ≤ M*s) (hr : t ≤ M*r) (stage : w^2 ≤ u^2+v^2)
    (h₀ : t*u^2 ≤ E) (h₁ : s*v^2 ≤ E₁) (h₂ : r*z^2 ≤ E₂) :
    t*(w+v+z)^2 ≤ 8*M*(E+E₁+E₂) := by
  have hsquare := history_square (z := z) (l := 0) stage
  rw [add_zero] at hsquare
  have h := mul_le_mul_of_nonneg_left hsquare ht
  have hM₀ : 0 ≤ M := by linarith only [hM]
  have ha := mul_le_mul_of_nonneg_right hM (mul_nonneg ht (sq_nonneg u))
  have hb := mul_le_mul_of_nonneg_right hs (sq_nonneg v)
  have hc := mul_le_mul_of_nonneg_right hr (sq_nonneg z)
  have hd := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₀ h₁) h₂) hM₀
  linarith only [h,ha,hb,hc,hd]

/-- The load bound after squaring. The factor K already includes the
constant of the bilinear estimate. F controls the consistency terms. -/
theorem weighted_load {t M K F f ξ l A : ℝ} (ht : 0 ≤ t) (hf : 0 ≤ f)
    (load : Real.sqrt t*f ≤ K*Real.sqrt t*ξ+F*l)
    (history : t*ξ^2 ≤ 8*M*A) :
    t*f^2 ≤ 16*M*K^2*A+2*F^2*l^2 := by
  have h := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) hf) load 2
  have h₂ : (K*Real.sqrt t*ξ+F*l)^2 ≤ 2*((K*Real.sqrt t*ξ)^2+(F*l)^2) := by
    nlinarith only [sq_nonneg (K*Real.sqrt t*ξ-F*l)]
  have h₃ := h.trans h₂
  rw [mul_pow,Real.sq_sqrt ht,mul_pow,mul_pow,Real.sq_sqrt ht,mul_pow] at h₃
  linarith only [h₃,mul_le_mul_of_nonneg_left history (sq_nonneg K)]

/-- The small coefficient is used before introducing the positive-time
constant b. This is the differential inequality for the combined test. -/
theorem absorb {t k μ C b M K F f l E E₁ E₂ n g u : ℝ}
    (ht : 0 < t) (hk : 0 ≤ k) (hμ : 0 < μ)
    (hE : 0 ≤ E+E₁+E₂)
    (test : E-E₁+k*u^2/2+k*t*g^2 ≤ k*(2*f*(C*n+t*g)))
    (inverse : n^2 ≤ E+E₁+E₂)
    (load : t*f^2 ≤ 16*M*K^2*(E+E₁+E₂)+2*F^2*l^2)
    (coefficient : dualCost C (μ/12)*(16*M*K^2) ≤ μ/12/t+b) :
    E-E₁+(k*u^2+k*t*g^2)/4 ≤
      k*(μ/6/t+b)*(E+E₁+E₂)+2*dualCost C (μ/12)*F^2*k*l^2 := by
  have hδ : 0 < μ/12 := by positivity
  have hD : 0 ≤ dualCost C (μ/12) := by unfold dualCost; positivity
  have h₁ := dual_test_young (n := n) (g := g) (f := f) (C := C) ht hδ
  have h₂ := mul_le_mul_of_nonneg_left inverse (div_nonneg hδ.le ht.le)
  have h₃ := mul_le_mul_of_nonneg_left load hD
  have h₄ := mul_le_mul_of_nonneg_right coefficient hE
  have hsum : 2*f*(C*n+t*g) ≤ t/2*g^2+(μ/6/t+b)*(E+E₁+E₂)+
      2*dualCost C (μ/12)*F^2*l^2 := by
    rw [show μ/6/t=2*(μ/12/t) by ring]
    linarith only [h₁,h₂,h₃,h₄]
  have h₅ := mul_le_mul_of_nonneg_left hsum hk
  linarith only [test,h₅,mul_nonneg hk (sq_nonneg u),mul_nonneg (mul_nonneg hk ht.le) (sq_nonneg g)]

end CNSAV.LocalAbsorption
