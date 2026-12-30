import CNSAV.Convection
import CNSAV.ClippedEnergy

/-! Real interpolation inequalities in the three discrete energy tests.
The order p is fixed in (1,3/2) throughout. The dual factor of the
order-p inner product has order p-1. -/

namespace CNSAV.Paper
open scoped RealInnerProductSpace

/-- Young coefficient on the first variable when the second coefficient
is prescribed. The exponent is the weight of the first variable. -/
noncomputable def youngCoeff (r C δ : ℝ) := (C/δ^(1-r))^(1/r)

/-- Weighted AM-GM with a freely chosen positive coefficient. -/
theorem scaled_young {x y r C δ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hr : 0 < r) (hr' : r < 1) (hC : 0 ≤ C) (hd : 0 < δ) :
    C*x^r*y^(1-r) ≤ youngCoeff r C δ*x+δ*y := by
  let A := youngCoeff r C δ
  have ha : 0 ≤ A := by unfold A youngCoeff; positivity
  have h : A^r*δ^(1-r) = C := by
    unfold A youngCoeff
    rw [← Real.rpow_mul (by positivity),one_div_mul_cancel hr.ne',Real.rpow_one,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hd _).ne']
  have hh := Real.geom_mean_le_arith_mean2_weighted hr.le (sub_nonneg.mpr hr'.le)
    (mul_nonneg ha hx) (mul_nonneg hd.le hy) (by ring)
  rw [Real.mul_rpow ha hx,Real.mul_rpow hd.le hy,mul_mul_mul_comm,h] at hh
  change _ ≤ A*x+δ*y
  rw [mul_assoc]
  exact hh.trans (add_le_add (mul_le_of_le_one_left (by positivity) hr'.le)
    (mul_le_of_le_one_left (by positivity) (by linarith)))

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The two fractional Hilbert norms and their interpolation inequalities.
L represents order p and D order p-1. The bilinear identity fixes their
relative normalization. -/
structure PowerScale (J : H ≃L[ℝ] V) (L D : V →ₗ[ℝ] V) (p K : ℝ) : Prop where
  /-- Lower endpoint of the spatial interpolation range. -/
  lower : 1 < p
  /-- Strict upper endpoint needed for extension by zero. -/
  upper : p < 3/2
  /-- Positive common constant. -/
  one : 1 ≤ K
  /-- Moving a positive Stokes operator between adjacent orders. -/
  pairing : ∀ v w, ⟪L v,L w⟫ = ⟪D v,D (stokesOperator J w)⟫
  /-- Upper interpolation between gradients and Stokes images. -/
  interpolate : ∀ v, ‖L v‖^2 ≤ K*(‖J.symm v‖^2)^(2-p)*(‖stokesOperator J v‖^2)^(p-1)
  /-- Higher interpolation between the gradient and order p+1. -/
  high : ∀ v, ‖L v‖^2 ≤ K*(‖J.symm v‖^2)^(1/p)*(‖D (stokesOperator J v)‖^2)^(1-1/p)

/-- The three applications of the spatial approximation and product lemmas,
and the discrete supremum norm embedding. No time trajectory occurs here. -/
structure Fractional (J : H ≃L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] V)
    (Z : Seminorm ℝ V) (L D : V →ₗ[ℝ] V) (p K : ℝ) : Prop extends
    PowerScale J L D p K, VelocityEstimates J B Z K where
  /-- The combined strong norm from the order-p embedding. -/
  embedding : ∀ v, Z v ≤ K*‖v‖^(1-1/p)*‖L v‖^(1/p)
  /-- Discrete fractional product with the RT correction. -/
  product : ∀ v w, ‖D (B v w)‖ ≤ K*Z v*‖L w‖
  /-- Hölder with the finite-exponent RT and gradient embeddings. -/
  transport : ∀ v w, ‖B v w‖^2 ≤ K*(‖v‖^2)^(p-1)*(‖J.symm v‖^2)^(2-p)*‖L w‖^2
  /-- Shifted solution for a convection load with an L² first argument. -/
  resolvent : ∀ v w z c, 0 < c → stokesShift J 1 c z=c • B v w →
    ‖L z‖ ≤ K*‖v‖*‖L w‖

variable {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {Z : Seminorm ℝ V}
    {L D : V →ₗ[ℝ] V} {p K s C q : ℝ}

/-- Interpolating two inverse powers of a common spatial scale. -/
theorem weighted_powers {x y r : ℝ} (hs : 0 < s) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h₁ : s*x ≤ C) (h₂ : s^2*y ≤ C) :
    s^(1+r)*(x^(1-r)*y^r) ≤ C := by
  have hc := (mul_nonneg hs.le hx).trans h₁
  have h := mul_le_mul (Real.rpow_le_rpow (by positivity) h₁ (sub_nonneg.mpr hr'))
    (Real.rpow_le_rpow (by positivity) h₂ hr) (by positivity) (by positivity)
  rw [Real.mul_rpow hs.le hx,Real.mul_rpow (by positivity) hy,mul_mul_mul_comm,
    ← Real.rpow_natCast_mul hs.le,← Real.rpow_add hs,
    show 1-r+(2:ℕ)*r=1+r by push_cast;ring] at h
  apply h.trans
  exact (Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hr') hr hc hc
    (sub_add_cancel 1 r)).trans_eq (by ring)

namespace PowerScale
variable (w : PowerScale J L D p K)
include w

/-- Exponent of the lower-order term in interpolation at the high test. -/
theorem exponent : 0 < 1/p ∧ 1/p < 1 :=
  ⟨one_div_pos.mpr (zero_lt_one.trans w.lower),
    (div_lt_one (zero_lt_one.trans w.lower)).mpr w.lower⟩

/-- The positive dissipation is exactly the squared order-(p+1) norm. -/
theorem stiffness (v : V) : ⟪L (stokesOperator J v),L v⟫ = ‖D (stokesOperator J v)‖^2 := by
  rw [w.pairing,real_inner_self_eq_norm_sq]

/-- Dual load test with the same normalization. -/
theorem test (f v : V) : |⟪L f,L v⟫| ≤ ‖D f‖*Real.sqrt ⟪L (stokesOperator J v),L v⟫ := by
  rw [w.pairing,w.stiffness,Real.sqrt_sq (norm_nonneg _)]
  exact abs_real_inner_le_norm _ _

/-- A vector bounded in all the basic spatial scales has the interpolated
bound with exponent p. -/
theorem scaled {v : V} (hs : 0 < s) (h : Scaled J s v C) :
    s^p*‖L v‖^2 ≤ K*C^2 := by
  have a := pow_le_pow_left₀ (by positivity) h.grad 2
  have b := pow_le_pow_left₀ (mul_nonneg hs.le (norm_nonneg _)) h.image 2
  rw [mul_pow,Real.sq_sqrt hs.le] at a
  rw [mul_pow] at b
  have hK := zero_le_one.trans w.one
  have hw := weighted_powers (r := p-1) hs (by linarith [w.lower]) (by linarith [w.upper])
    (sq_nonneg _) (sq_nonneg _) a b
  rw [show 1+(p-1)=p by ring,show 1-(p-1)=2-p by ring] at hw
  apply (mul_le_mul_of_nonneg_left (w.interpolate v) (Real.rpow_nonneg hs.le _)).trans
  linarith only [mul_le_mul_of_nonneg_left hw hK]

end PowerScale


/-- The stage coefficient absorbs the time-weight derivative in the
fractional test. It depends on the fixed lower node ratio q. -/
noncomputable def stageCoeff (p K q : ℝ) := 1+youngCoeff (1/p) (2/q*K) (q/2)

/-- The same stage coefficient works on both sides of the physical cutoff. -/
theorem PowerScale.high_test (w : PowerScale J L D p K) (v : V)
    (hs : 0 < s) (hq : 0 < q) :
    (2/q)*s^(p-1)*‖L v‖^2 ≤ q/2*s^p*⟪L (stokesOperator J v),L v⟫+
      stageCoeff p K q*‖J.symm v‖^2 := by
  have hK := zero_le_one.trans w.one
  have hp := zero_lt_one.trans w.lower
  have h := scaled_young (r := 1/p) (C := 2/q*K) (δ := q/2) (sq_nonneg ‖J.symm v‖)
    (show 0 ≤ s^p*‖D (stokesOperator J v)‖^2 by positivity)
    w.exponent.1 w.exponent.2 (by positivity) (by positivity)
  rw [Real.mul_rpow (by positivity) (sq_nonneg _),← Real.rpow_mul hs.le,
    show p*(1-1/p)=p-1 by field_simp] at h
  rw [w.stiffness,stageCoeff]
  apply (mul_le_mul_of_nonneg_left (w.high v) (by positivity : 0 ≤ 2/q*s^(p-1))).trans
  linarith only [h,sq_nonneg ‖J.symm v‖]

/-- Finite-exponent transport followed by weighted Young. The small
gradient coefficient is chosen only after fixing the history constants. -/
theorem Fractional.transport_test (w : Fractional J B Z L D p K)
    {v : V} (hs : 0 < s) (hv : Scaled J s v C) {δ : ℝ} (hd : 0 < δ) (x : V) :
    s^2*‖B x v‖^2 ≤ youngCoeff (p-1) (K^2*C^2) δ*‖x‖^2+δ*(s*‖J.symm x‖^2) := by
  have hk := zero_le_one.trans w.one
  have h := scaled_young (r := p-1) (C := K^2*C^2) (sq_nonneg ‖x‖)
    (mul_nonneg hs.le (sq_nonneg ‖J.symm x‖)) (by linarith [w.lower])
    (by linarith [w.upper]) (by positivity) hd
  rw [show 1-(p-1)=2-p by ring,Real.mul_rpow hs.le (sq_nonneg _)] at h
  have he := w.toPowerScale.scaled hs hv
  apply (mul_le_mul_of_nonneg_left (w.transport x v) (sq_nonneg s)).trans
  apply le_trans _ h
  have ht : s^2=s^(2-p)*s^p := by
    rw [← Real.rpow_add hs,sub_add_cancel,Real.rpow_two]
  rw [ht]
  have h₁ := mul_le_mul_of_nonneg_left he
    (show 0 ≤ K*(‖x‖^2)^(p-1)*(‖J.symm x‖^2)^(2-p)*s^(2-p) by positivity)
  linarith only [h₁]

/-- Squared mass identity for the unit-viscosity resolvent. -/
theorem shift_energy {a v : V} (ha : stokesShift J 1 s a=v) :
    ‖a‖^2+2*s*‖J.symm a‖^2+s^2*‖stokesOperator J a‖^2 = ‖v‖^2 := by
  change a+(s*1) • stokesOperator J a=v at ha
  rw [mul_one] at ha
  rw [← ha,norm_add_sq_real,real_inner_smul_right,real_inner_comm,
    stokesOperator_energy,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

/-- The shifted Stokes solve contracts mass and gradient and smooths by
up to two spatial orders. -/
theorem shift_estimates {a v : V} (hs : 0 < s) (ha : stokesShift J 1 s a=v) :
    Scaled J s a ‖v‖ ∧ ‖J.symm a‖ ≤ ‖J.symm v‖ := by
  have h := shift_energy ha
  have h₁ : 0 ≤ s*‖J.symm a‖^2 := by positivity
  have h₂ : 0 ≤ s^2*‖stokesOperator J a‖^2 := by positivity
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith only [h,h₁,h₂])
  · apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
    rw [mul_pow,Real.sq_sqrt hs.le]
    linarith only [h,h₁,h₂,sq_nonneg ‖a‖]
  · apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
    rw [mul_pow]
    linarith only [h,h₁,sq_nonneg ‖a‖]
  · change a+(s*1) • stokesOperator J a=v at ha
    have hw := congrArg (fun x => ⟪stokesOperator J a,x⟫) ha
    simp only [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,mul_one,
      stokesOperator_energy,test_stokesOperator J a v] at hw
    have b := real_inner_le_norm (J.symm a) (J.symm v)
    nlinarith only [hw,b,norm_nonneg (J.symm a),norm_nonneg (J.symm v),
      mul_nonneg hs.le (sq_nonneg ‖stokesOperator J a‖)]

/-- Contraction in the fractional norm follows from the same bilinear test. -/
theorem PowerScale.contract (w : PowerScale J L D p K) {a v : V} (hs : 0 ≤ s)
    (ha : stokesShift J 1 s a=v) : ‖L a‖ ≤ ‖L v‖ := by
  change a+(s*1) • stokesOperator J a=v at ha
  have h := congrArg (fun x => ⟪L x,L a⟫) ha
  simp only [mul_one,map_add,map_smul,inner_add_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,w.stiffness] at h
  nlinarith only [h,real_inner_le_norm (L v) (L a),norm_nonneg (L a),
    norm_nonneg (L v),mul_nonneg hs (sq_nonneg ‖D (stokesOperator J a)‖)]

end CNSAV.Paper
