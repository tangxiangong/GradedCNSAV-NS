import CNSAV.EndpointBudget

/-! Control of the lower mass by an arbitrary quadratic K budget through a single scalar resolvent. -/

namespace CNSAV.Scale
open Set MeasureTheory Filter Metric
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {L : Couple V} {x : V} {m a b C d r : ℝ}

private theorem scalar_comparison (h : m ≤ a+b) (hm : 0 ≤ m) (d : ℝ) :
    d^2*1/(1+d^2*1)*m^2 ≤ 2*(a^2+d^2*b^2) := by
  have he := pow_le_pow_left₀ hm h 2
  have hs : m^2 ≤ 2*(a^2+b^2) := by nlinarith only [he,sq_nonneg (a-b)]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg d),sq_nonneg a,
    sq_nonneg (d^2*b)]

/-- If every splitting controls the mass by the sum of the two endpoint
costs, then the scalar resolvent integral controls its square. -/
theorem Couple.Budget.square (hb : L.Budget x r C) (hr : r ∈ Ioo (0:ℝ) 1)
    (hm : 0 ≤ m) (h : ∀ z ∈ L.high, m ≤ L.lo (x-z)+L.hi z) :
    normal r*m^2 ≤ 2*C^2 := by
  have h₀ (d : ℝ) : d^2*1/(1+d^2*1)*m^2 ≤ 2*L.key x d := by
    apply (div_le_iff₀' zero_lt_two).mp
    exact L.lower x fun z hz => (div_le_iff₀' zero_lt_two).mpr (scalar_comparison (h z hz) hm d)
  have h₁ := (scalar_integrable hr zero_lt_one).mul_const (m^2)
  have h₂ := hb.1.const_mul 2
  have he := setIntegral_mono_on h₁ h₂ measurableSet_Ioi (fun d hd => by
    change weight r d*(d^2*1/(1+d^2*1))*m^2 ≤ 2*(weight r d*L.key x d)
    rw [mul_assoc,mul_left_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (h₀ d) (weight_nonneg r hd))
  rw [integral_mul_const,scalar_integral hr zero_lt_one,Real.one_rpow,mul_one,
    integral_const_mul] at he
  exact he.trans (mul_le_mul_of_nonneg_left hb.2 zero_le_two)

/-- Domain-independent coefficient of the lower norm. -/
noncomputable def massFactor (r : ℝ) := Real.sqrt (2/normal r)

/-- Linear form of the lower endpoint bound for the same normalization
as the discrete scale. -/
theorem Couple.Budget.mass (hb : L.Budget x r C) (hr : r ∈ Ioo (0:ℝ) 1)
    (hC : 0 ≤ C) (hm : 0 ≤ m) (h : ∀ z ∈ L.high, m ≤ L.lo (x-z)+L.hi z) :
    m ≤ massFactor r*C := by
  have hp := normal_pos hr
  apply (sq_le_sq₀ hm (by unfold massFactor; positivity)).mp
  rw [mul_pow,massFactor,Real.sq_sqrt (by positivity),div_mul_eq_mul_div,le_div_iff₀' hp]
  exact hb.square hr hm h

end CNSAV.Scale
