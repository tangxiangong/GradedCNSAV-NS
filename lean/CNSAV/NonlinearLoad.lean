import CNSAV.LinearEstimates

/-! The two unprojected advective loads. Transfer of the derivative
uses the actual normal-flux projection. The missing consistency term
in a comparison of two differently advected solutions is kept explicit. -/

namespace CNSAV.Spatial
open Set Filter
open scoped RealInnerProductSpace Topology

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {K L P Q : W →L[ℝ] W} {t a s T C h : ℝ}
variable {X : Fields W} {ε A R b : ℝ}
variable {D : W →L[ℝ] W} {x y z : W}

/-- Properties of the mass projection onto solenoidal RT fields
needed for comparison on the full ambient space. -/
structure Flux (X : Fields W) (P D : W →L[ℝ] W) : Prop where
  /-- Orthogonal projections are contractive. -/
  mass : ∀ x, ‖D x‖ ≤ ‖x‖
  /-- The RT space is continuously solenoidal with zero normal trace. -/
  solenoidal : ∀ x, P (D x)=D x
  /-- On each fixed triangulation the output is piecewise polynomial. -/
  bounded : ∀ x, D x ∈ X.bounded

/-- Mass error of the advecting velocity, separating the projection
error of the continuous solution from the velocity error. -/
theorem Flux.error (d : Flux X P D) (x y : W) :
    ‖x-D y‖ ≤ ‖x-y‖+‖x-D x‖ := by
  have h := norm_sub_le_norm_sub_add_norm_sub x (D x) (D y)
  rw [← map_sub,add_comm] at h
  exact h.trans (add_le_add (d.mass _) le_rfl)

/-- Weak product difference, tested with a regular continuous Stokes
velocity. This is the row-wise tensor decomposition after integration
by parts, with the error allowed to be merely square integrable. -/
theorem tensor_difference (e : FieldEstimates X P ε C) (d : Flux X P D)
    (hx : x ∈ X.reg) (hs : P x=x) (hy : y ∈ X.dir) (hz : z ∈ X.reg) :
    |⟪X.adv x x-X.adv (D y) y,z⟫| ≤
      X.gp ε z*(X.lp (1-ε) x+X.lp (1-ε) (D y))*(‖x-y‖+‖x-D x‖) := by
  have h₁ := X.finite hx
  have h₂ := X.regular hx
  have h₃ := X.regular hz
  have hd := d.bounded y
  have h₄ := e.left (x-D y) (X.bounded.sub_mem h₁ hd) z hz x h₂
  rw [X.adv_sub _ h₁ _ hd _ h₃,inner_sub_left] at h₄
  have h₅ := e.right (D y) hd z hz (x-y)
  rw [inner_sub_right] at h₅
  have h₆ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (d.error x y) (X.gp_nonneg ε z)) (X.lp_nonneg (1-ε) x)
  have h₇ := mul_nonneg (mul_nonneg (X.gp_nonneg ε z) (X.lp_nonneg (1-ε) (D y))) (norm_nonneg (x-D x))
  rw [inner_sub_left,e.skew _ h₁ hs _ h₂ _ h₃,e.skew _ hd (d.solenoidal y) _ hy _ h₃]
  rw [abs_le] at h₄ h₅ ⊢
  constructor <;> linarith only [h₄.1,h₄.2,h₅.1,h₅.2,h₆,h₇]

/-- The weighted coefficient in front of the velocity and RT consistency errors. -/
noncomputable def coefficient (X : Fields W) (D : W →L[ℝ] W) (ε t : ℝ) (x y : W) :=
  t^(ε/2)*(X.lp (1-ε) x+X.lp (1-ε) (D y))

/-- A uniform bound on the weighted finite-exponent coefficient from
the mass and the two square-root weighted supremum bounds. -/
theorem coefficient_bound (e : FieldEstimates X P ε C) (d : Flux X P D)
    (he : 0 < ε) (he' : ε < 1) (ht : 0 < t) (hx : x ∈ X.reg)
    (mx : ‖x‖ ≤ R) (my' : ‖y‖ ≤ R)
    (sx : Real.sqrt t*X.lp 0 x ≤ A) (sy : Real.sqrt t*X.lp 0 (D y) ≤ A) :
    0 ≤ coefficient X D ε t x y ∧ coefficient X D ε t x y ≤ 2*R^(1-ε)*A^ε := by
  have h (w : W) (hw : w ∈ X.bounded) (hm : ‖w‖ ≤ R) (hs : Real.sqrt t*X.lp 0 w ≤ A) :
      t^(ε/2)*X.lp (1-ε) w ≤ R^(1-ε)*A^ε := by
    have h₁ := e.interpolate w hw (1-ε) (sub_pos.mpr he') (by linarith)
    rw [sub_sub_cancel] at h₁
    exact lp_power ht he he' (norm_nonneg _) (X.lp_nonneg 0 w) hm hs h₁
  unfold coefficient
  refine ⟨mul_nonneg (by positivity) (add_nonneg (X.lp_nonneg _ _) (X.lp_nonneg _ _)),?_⟩
  linarith only [h x (X.finite hx) mx sx,h (D y) (d.bounded y) ((d.mass y).trans my') sy]

/-- The first part of the differentiated comparison uses the discrete
force against the Stokes difference. -/
theorem transport_load (e : FieldEstimates X P ε C) (d : Flux X P D)
    (he : 0 < ε) (he' : ε < 1) (hs : 0 < s) (hR : 0 ≤ R) (hy : y ∈ X.dir)
    (hm : ‖y‖ ≤ R) (hu : Real.sqrt s*X.lp 0 (D y) ≤ R) (hg : Real.sqrt s*X.grad y ≤ R)
    (hz : z ∈ X.dir) (hw : X.lp (1-ε) z ≤ A) :
    |⟪X.adv (D y) y,z⟫| ≤ R^2*s^(ε/2-1)*A := by
  have he₁ : 0 < 1-ε := sub_pos.mpr he'
  have he₂ : 1-ε < 1 := by linarith
  have h₁ := e.interpolate _ (d.bounded y) ε he he'
  have h₂ := lp_power (ε := 1-ε) (z := X.lp ε (D y)) hs he₁ he₂ (norm_nonneg (D y)) (X.lp_nonneg 0 (D y))
    ((d.mass _).trans hm) hu (by rw [sub_sub_cancel];exact h₁)
  rw [sub_sub_cancel,mul_comm (R^ε),complementary hR] at h₂
  have h₃ := force_power hs (X.grad_nonneg _) h₂ hg hR
  rw [← pow_two] at h₃
  exact (e.test _ (d.bounded _) _ hy _ hz).trans
    (mul_le_mul h₃ hw (X.lp_nonneg _ _) (by positivity))

/-- The second part of the differentiated comparison. The RT projection
error is kept distinct from the unknown mass error. -/
theorem transport_error (e : FieldEstimates X P ε C) (d : Flux X P D)
    (hs : 0 < s) (hx : x ∈ X.reg) (hp : P x=x) (hy : y ∈ X.dir) (hz : z ∈ X.reg)
    (hg : X.gp ε z ≤ A) (hD : ‖x-D x‖ ≤ b) :
    |⟪X.adv x x-X.adv (D y) y,z⟫| ≤
      A*s^(-(ε/2))*coefficient X D ε s x y*(‖x-y‖+b) := by
  have ha := (X.gp_nonneg _ _).trans hg
  have h := add_nonneg (X.lp_nonneg (1-ε) x) (X.lp_nonneg (1-ε) (D y))
  have h₁ := mul_le_mul (mul_le_mul_of_nonneg_right hg h) (add_le_add (le_refl ‖x-y‖) hD)
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg ha h)
  apply (tensor_difference e d hx hp hy hz).trans
  unfold coefficient
  rw [mul_assoc A,← mul_assoc (s^_),← Real.rpow_add hs,neg_add_cancel,Real.rpow_zero,one_mul]
  exact h₁

end CNSAV.Spatial
