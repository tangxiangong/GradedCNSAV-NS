import CNSAV.StokesPowers
import CNSAV.TimeWeightedStep

/-! The quadratic K functional on the discrete Stokes scale. Completing
the square mode by mode gives its value and the common resolvent
minimizer at every order. -/

namespace CNSAV.Scale
open Set
open scoped RealInnerProductSpace BigOperators

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
    (J : H ≃L[ℝ] V) {s r ℓ p d c : ℝ}

/-- A trial value at lower order ℓ, length d and comparison vector z. -/
noncomputable def trial (ℓ d : ℝ) (v z : V) :=
  ‖power J ℓ (v-z)‖^2+d^2*‖power J (ℓ+1) z‖^2

/-- The common minimizer of the real interpolation trial values. -/
noncomputable def minimizer (d : ℝ) : V →ₗ[ℝ] V :=
  diagonal J (fun i => (1+d^2*eig J i)⁻¹)

/-- Evaluation of the minimal squared cost at each interpolation scale. -/
noncomputable def ksq (ℓ d : ℝ) (v : V) :=
  ∑ i, eig J i^ℓ*(d^2*eig J i/(1+d^2*eig J i))*((modes J).repr v i)^2

/-- Coordinates of the minimizer. -/
theorem repr_min (d : ℝ) (v : V) (i : Fin (Module.finrank ℝ V)) :
    (modes J).repr (minimizer J d v) i=(modes J).repr v i/(1+d^2*eig J i) := by
  rw [minimizer,repr_diagonal,div_eq_inv_mul]

/-- The shifted Stokes equation satisfied by every minimizer. -/
theorem min_eq (d : ℝ) (v : V) : stokesShift J 1 (d^2) (minimizer J d v)=v := by
  apply (modes J).repr.injective
  ext i
  let z := minimizer J d v
  change (modes J).repr (z+(d^2*1) • stokesOperator J z) i=_
  rw [map_add,map_smul,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,repr_stokes]
  unfold z
  rw [repr_min]
  have h := eig_pos J i
  field_simp

/-- The minimizer commutes with the discrete stiffness map. -/
theorem commute (d : ℝ) (v : V) :
    stokesOperator J (minimizer J d v)=minimizer J d (stokesOperator J v) := by
  apply (modes J).repr.injective
  ext i
  rw [repr_stokes,repr_min,repr_min,repr_stokes,mul_div_assoc]

private theorem complete_square {a : ℝ} (ha : 0 < a) (ℓ d x y : ℝ) :
    a^ℓ*(x-y)^2+d^2*(a^(ℓ+1)*y^2)=a^ℓ*(d^2*a/(1+d^2*a))*x^2+
      a^ℓ*(1+d^2*a)*(y-x/(1+d^2*a))^2 := by
  rw [Real.rpow_add_one ha.ne']
  field_simp
  ring

/-- Exact excess of any trial value over the minimum. -/
theorem trial_eq (ℓ d : ℝ) (v z : V) :
    trial J ℓ d v z=ksq J ℓ d v+
      ∑ i, eig J i^ℓ*(1+d^2*eig J i)*
        ((modes J).repr z i-(modes J).repr (minimizer J d v) i)^2 := by
  rw [trial,squared,squared,Finset.mul_sum,← Finset.sum_add_distrib,ksq,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sub,PiLp.sub_apply,repr_min,complete_square (eig_pos J i)]

/-- The trial at the minimizer attains the stated value. -/
theorem attained (ℓ d : ℝ) (v : V) : trial J ℓ d v (minimizer J d v)=ksq J ℓ d v := by
  simp [trial_eq]

/-- The K functional is a minimum, also for the zero vector. -/
theorem minimum (ℓ d : ℝ) (v z : V) : ksq J ℓ d v ≤ trial J ℓ d v z := by
  rw [trial_eq]
  apply le_add_of_nonneg_right
  exact Finset.sum_nonneg fun i _ => by have := eig_pos J i; positivity

/-- Nonnegativity of the squared K functional. -/
theorem ksq_nonneg (ℓ d : ℝ) (v : V) : 0 ≤ ksq J ℓ d v := by
  rw [← attained,trial]
  positivity

/-- Polarization formula for the minimum, in the lower-order inner product. -/
theorem minimum_inner (ℓ d : ℝ) (v : V) :
    ksq J ℓ d v=⟪power J ℓ (v-minimizer J d v),power J ℓ v⟫ := by
  rw [inner_repr J,ksq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [repr_power,repr_power,map_sub,PiLp.sub_apply,repr_min,mul_mul_mul_comm
    (eig J i^(ℓ/2)) _ (eig J i^(ℓ/2)),← Real.rpow_add (eig_pos J i),add_halves]
  have h := eig_pos J i
  field_simp
  ring

/-- Monotonicity in the positive length parameter. -/
theorem ksq_mono (ℓ : ℝ) (v : V) (hd : 0 ≤ d) (hc : d ≤ c) :
    ksq J ℓ d v ≤ ksq J ℓ c v := by
  apply (minimum J ℓ d v (minimizer J c v)).trans
  rw [← attained,trial,trial]
  gcongr

/-- Both endpoint upper bounds by using zero and the vector itself. -/
theorem endpoints (ℓ d : ℝ) (v : V) : ksq J ℓ d v ≤
    min (‖power J ℓ v‖^2) (d^2*‖power J (ℓ+1) v‖^2) := by
  exact le_min (by simpa [trial] using minimum J ℓ d v 0)
    (by simpa [trial] using minimum J ℓ d v v)

/-- A pointwise interpolation bound, without any grid-dependent constant. -/
theorem ksq_upper (ℓ : ℝ) (v : V) (hr : r ∈ Ioo (0:ℝ) 1) (hd : 0 < d) :
    ksq J ℓ d v ≤ (d^r)^2*‖power J (ℓ+r) v‖^2 := by
  rw [ksq,squared,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have he := eig_pos J i
  let z := d^2*eig J i
  have hz : 0 < z := by unfold z; positivity
  have h : z/(1+z) ≤ z^r := by
    rcases le_total z 1 with h|h
    · exact (div_le_self hz.le (le_add_of_nonneg_right hz.le)).trans
        (Real.self_le_rpow_of_le_one hz.le h hr.2.le)
    · exact (div_le_one_of_le₀ (by linarith) (by positivity)).trans (Real.one_le_rpow h hr.1.le)
  have h₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg he.le ℓ)) (sq_nonneg ((modes J).repr v i))
  apply h₁.trans_eq
  unfold z
  rw [Real.mul_rpow (sq_nonneg _) he.le,Real.rpow_add he,← Real.rpow_natCast_mul hd.le,
    ← Real.rpow_mul_natCast hd.le,mul_comm r (↑(2:ℕ))]
  ring

end CNSAV.Scale
