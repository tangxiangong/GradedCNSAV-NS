import CNSAV.StrongTransfer

/-! Interpolation and duality for the Stokes operator difference. All
bounds are for the unit ball of ambient mass tests, so neither the
initial datum nor the forcing needs to be discretely solenoidal. -/

namespace CNSAV.Spatial
open Set Filter
open scoped RealInnerProductSpace Topology

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {K L P Q : W →L[ℝ] W} {t a s T C h : ℝ}
variable {X : Fields W} {ε A R b : ℝ}

/-- The inverse equation identifies a stationary lift of every
homogeneous velocity at strictly positive time. -/
theorem Heat.lift (u : Heat K P) (x : W) (ht : 0 < t) :
    K (-u.first t x)=u.E t x := by rw [map_neg,u.ode x t ht,neg_neg]

/-- Uniform mass and Dirichlet estimates for either projected operator. -/
theorem Conforming.smoothing (p : Conforming X K P) (u : Heat K P)
    (ht : 0 < t) {x : W} (hx : ‖x‖ ≤ 1) :
    u.E t x ∈ X.dir ∧ ‖u.E t x‖ ≤ 1 ∧ Real.sqrt t*X.grad (u.E t x) ≤ 2 := by
  have ea := p.domain (-u.first t x)
  rw [u.lift x ht] at ea
  refine ⟨ea,(u.mass p.inverse x ht.le).trans hx,?_⟩
  apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (X.grad_nonneg _)) (by norm_num)).mp
  rw [mul_pow,Real.sq_sqrt ht.le]
  linarith only [(p.weighted u x ht).1,pow_le_pow_left₀ (norm_nonneg _) hx 2,
    mul_nonneg ht.le (sq_nonneg (X.grad (u.E t x)))]

/-- Interpolation coefficient for the derivative of the continuous
Stokes evolution, tested in the complementary Lebesgue space. -/
noncomputable def gradientCost (ε C : ℝ) := C*((2*C)^(1-ε)*2^ε)

/-- Continuous gradient smoothing in the exponent 2/ε. -/
theorem ContinuousStokes.gradient (p : ContinuousStokes X K P C)
    (u : Heat K P) (e : FieldEstimates X P ε C)
    (he : 0 < ε) (he' : ε < 1) (ht : 0 < t) {x : W} (hx : ‖x‖ ≤ 1) :
    u.E t x ∈ X.reg ∧ X.gp ε (u.E t x) ≤ gradientCost ε C*t^(ε/2-1) := by
  have hc := zero_le_one.trans e.one
  have h := p.regularity (-u.first t x)
  have hd := p.domain (-u.first t x)
  rw [u.lift x ht] at hd h
  rw [norm_neg] at h
  have h₁ : t*X.hess (u.E t x) ≤ 2*C*1^2 := by
    linarith only [hc,mul_le_mul_of_nonneg_left h ht.le,
      mul_le_mul_of_nonneg_left (p.conforming.weighted u x ht).2 hc,
      mul_le_mul_of_nonneg_left hx hc]
  have h₂ := (p.conforming.smoothing u ht hx).2.2
  have hw := mixed_powers ht zero_lt_one he he' (X.hess_nonneg _) (X.grad_nonneg _) h₁ h₂
  rw [Real.one_rpow,mul_one] at hw
  refine ⟨hd,(e.gradient _ hd).trans ?_⟩
  rw [mul_assoc,gradientCost,mul_assoc]
  exact mul_le_mul_of_nonneg_left hw hc

/-- Common scaled mass-error constant for homogeneous data. -/
noncomputable def differenceCost (C : ℝ) := 2+22*C

/-- Interpolation coefficient in the space dual to the discrete load. -/
noncomputable def velocityCost (ε C : ℝ) := C*((differenceCost C)^(1-ε)*4^ε)

/-- Simultaneous scaled mass and finite-exponent estimates for the
difference on the ambient Hilbert space. Integration on the two half
intervals transfers the stationary error before interpolation. -/
theorem linear_difference [CompleteSpace W] (p : ContinuousStokes X K P C) (q : Conforming X L Q)
    (u : Heat K P) (v : Heat L Q) (e : FieldEstimates X P ε C)
    (he : 0 < ε) (he' : ε < 1) (hh : 0 < h) (stationary : ‖K-L‖ ≤ C*h^2)
    (ht : 0 < t) {x : W} (hx : ‖x‖ ≤ 1) :
    let z := (u.E t-v.E t) x
    z ∈ X.dir ∧ ‖z‖ ≤ differenceCost C*layer ε h t ∧
    X.lp (1-ε) z ≤ velocityCost ε C*h^(2-2*ε)*t^(ε/2-1) := by
  intro z
  have hc := zero_le_one.trans e.one
  have h₁ := p.conforming.smoothing u ht hx
  have h₂ := q.smoothing v ht hx
  have hd : z ∈ X.dir := X.dir.sub_mem h₁.1 h₂.1
  have h₃ : Real.sqrt t*X.grad z ≤ 4 := by
    have ha := mul_le_mul_of_nonneg_left (X.grad_sub _ h₁.1 _ h₂.1)
      (Real.sqrt_nonneg t)
    rw [mul_add] at ha
    exact ha.trans (by linarith only [h₁.2.2,h₂.2.2])
  have hevol := split_rate u v p.conforming q ht stationary
  have hz : ‖z‖ ≤ min 2 (22*C*h^2/t) :=
    ((u.E t-v.E t).le_opNorm x).trans ((mul_le_of_le_one_right (norm_nonneg _) hx).trans hevol)
  have h₄ : t*‖z‖ ≤ differenceCost C*h^2 := by
    have ha := (le_div_iff₀ ht).mp (hz.trans (min_le_right _ _))
    unfold differenceCost
    linarith only [ha,sq_nonneg h]
  have h₅ : ‖z‖ ≤ differenceCost C :=
    (hz.trans (min_le_left _ _)).trans (le_add_of_nonneg_right (by positivity))
  refine ⟨hd,layer_of_min ht hh he he' (norm_nonneg _) h₅ h₄,?_⟩
  have hi := mixed_powers ht hh he he' (norm_nonneg z) (X.grad_nonneg _) h₄ h₃
  apply (e.velocity _ hd).trans
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hi hc).trans_eq (by unfold velocityCost; ring)

end CNSAV.Spatial
