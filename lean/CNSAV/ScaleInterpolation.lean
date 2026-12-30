import CNSAV.StokesPowers
import CNSAV.TimeWeightedStep
import Mathlib.Analysis.MeanInequalities

/-! Logarithmic convexity and duality on the discrete Hilbert scale.
The estimates have no dimension or eigenvalue in their constants. -/

namespace CNSAV.Scale
open Set
open scoped RealInnerProductSpace BigOperators

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
    (J : H ≃L[ℝ] V) {s r ℓ p d c : ℝ}

/-- Finite Hölder for two complementary powers of nonnegative sequences. -/
theorem holder {ι : Type*} [Fintype ι] (hr : 0 < r) (hs : 0 < s) (hrs : r+s=1)
    {f g : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    ∑ i, (f i)^r*(g i)^s ≤ (∑ i, f i)^r*(∑ i, g i)^s := by
  have hpq : Real.HolderConjugate (1/r) (1/s) := Real.holderConjugate_iff.mpr
    ⟨(lt_div_iff₀ hr).mpr (by linarith),by simpa only [one_div,inv_inv]⟩
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq
    (fun i _ => Real.rpow_nonneg (hf i) r) (fun i _ => Real.rpow_nonneg (hg i) s)
  simpa only [← Real.rpow_mul (hf _),← Real.rpow_mul (hg _),
    mul_inv_cancel₀ hr.ne',mul_inv_cancel₀ hs.ne',Real.rpow_one,one_div,inv_inv] using h

private theorem split_power {x a b : ℝ} (hx : 0 < x) (hy : 0 ≤ d)
    (hr : 0 < r) (hs : 0 < s) (hrs : r+s=1) :
    x^(r*a+s*b)*d=(x^a*d)^r*(x^b*d)^s := by
  rw [Real.mul_rpow (by positivity) hy,Real.mul_rpow (by positivity) hy,
    mul_mul_mul_comm,← Real.rpow_mul hx.le,← Real.rpow_mul hx.le,← Real.rpow_add hx,
    mul_comm a,mul_comm b,← Real.rpow_add_of_nonneg hy hr.le hs.le,hrs,Real.rpow_one]

/-- Logarithmic convexity of squared norms at arbitrary orders a and b. -/
theorem convex_sq (a b : ℝ) (hr : 0 < r) (hs : 0 < s) (hrs : r+s=1) (v : V) :
    ‖power J (r*a+s*b) v‖^2 ≤ (‖power J a v‖^2)^r*(‖power J b v‖^2)^s := by
  rw [squared,squared,squared]
  exact (Finset.sum_congr rfl (fun i _ => split_power (a := a) (b := b)
    (eig_pos J i) (sq_nonneg ((modes J).repr v i)) hr hs hrs)).le.trans
    (holder hr hs hrs (fun i => mul_nonneg (Real.rpow_nonneg (eig_pos J i).le _) (sq_nonneg _))
      (fun i => mul_nonneg (Real.rpow_nonneg (eig_pos J i).le _) (sq_nonneg _)))

/-- The same interpolation estimate for norms. -/
theorem convex (a b : ℝ) (hr : 0 < r) (hs : 0 < s) (hrs : r+s=1) (v : V) :
    ‖power J (r*a+s*b) v‖ ≤ ‖power J a v‖^r*‖power J b v‖^s := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,← Real.rpow_mul_natCast (norm_nonneg _),← Real.rpow_mul_natCast (norm_nonneg _),
    mul_comm r (↑(2:ℕ)),mul_comm s (↑(2:ℕ)),Real.rpow_natCast_mul (norm_nonneg _),
    Real.rpow_natCast_mul (norm_nonneg _)]
  exact convex_sq J a b hr hs hrs v

/-- Gradient interpolation between the mass and order p. -/
theorem first (hp : 1 < p) (v : V) :
    ‖J.symm v‖ ≤ ‖v‖^(1-1/p)*‖power J p v‖^(1/p) := by
  have h := zero_lt_one.trans hp
  have e := convex J 0 p (sub_pos.mpr ((div_lt_one h).mpr hp)) (one_div_pos.mpr h)
    (sub_add_cancel _ _) v
  rwa [mul_zero,zero_add,one_div_mul_cancel h.ne',power_one,power_zero] at e

/-- Interpolation of order p between orders one and two. -/
theorem upper (hp : 1 < p) (hq : p < 2) (v : V) :
    ‖power J p v‖^2 ≤ (‖J.symm v‖^2)^(2-p)*(‖stokesOperator J v‖^2)^(p-1) := by
  have e := convex_sq J 1 2 (sub_pos.mpr hq) (sub_pos.mpr hp) (by ring) v
  rwa [show (2-p)*1+(p-1)*2=p by ring,power_one,power_two] at e

/-- Interpolation between the two orders in the gradient energy test. -/
theorem higher (hp : 1 < p) (v : V) :
    ‖power J p v‖^2 ≤ (‖J.symm v‖^2)^(1/p)*(‖power J (p-1) (stokesOperator J v)‖^2)^(1-1/p) := by
  have h := zero_lt_one.trans hp
  have e := convex_sq J 1 (p-1+2) (one_div_pos.mpr h)
    (sub_pos.mpr ((div_lt_one h).mpr hp)) (by ring) v
  rw [show 1/p*1+(1-1/p)*(p-1+2)=p by field_simp;ring,power_one] at e
  rwa [image]

/-- A bound on all dual pairings controls the multiplier of opposite order. -/
theorem dual {v : V} (hc : 0 ≤ c) (test : ∀ w, |⟪v,w⟫| ≤ c*‖power J s w‖) :
    ‖power J (-s) v‖ ≤ c := by
  let z := power J (-s) v
  have h := test (power J (-s) z)
  rw [← transfer,compose,add_neg_cancel,power_zero] at h
  change |⟪z,z⟫| ≤ c*‖z‖ at h
  rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _),sq] at h
  by_cases hz : z=0
  · change ‖z‖ ≤ c
    rwa [hz,norm_zero]
  · exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hz)

/-- Resolvent smoothing for the two-derivative shift, tested on the
same real scale as the load. -/
theorem shifted {v w : V} (hc : 0 < c) (eq : stokesShift J 1 c w=c • v) (p : ℝ) :
    ‖power J p w‖ ≤ ‖power J (-(2-p)) v‖ := by
  let z := power J p w
  have h := congrArg (fun x => ⟪power J (-(2-p)) x,z⟫) eq
  change ⟪power J (-(2-p)) (w+(c*1) • stokesOperator J w),z⟫=
    ⟪power J (-(2-p)) (c • v),z⟫ at h
  rw [mul_one,map_add,map_smul,map_smul,image,show -(2-p)+2=p by ring,inner_add_left,
    real_inner_smul_left,real_inner_smul_left] at h
  have e : ⟪power J (-(2-p)) w,z⟫=‖power J (p-1) w‖^2 := by
    unfold z
    rw [transfer,compose,← real_inner_self_eq_norm_sq,transfer,compose,
      show -(2-p)+p=p-1+(p-1) by ring]
  rw [e] at h
  change _+c*⟪z,z⟫=_ at h
  rw [real_inner_self_eq_norm_sq] at h
  have hm := mul_le_mul_of_nonneg_left (real_inner_le_norm (power J (-(2-p)) v) z) hc.le
  change ‖z‖ ≤ _
  rcases (norm_nonneg z).eq_or_lt with hz|hz
  · exact hz.symm.trans_le (norm_nonneg _)
  apply le_of_mul_le_mul_right _ (mul_pos hc hz)
  linarith only [h,hm,sq_nonneg ‖power J (p-1) w‖]

end CNSAV.Scale
