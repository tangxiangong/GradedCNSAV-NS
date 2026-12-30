import CNSAV.KIntegral

/-! Quadratic real interpolation between two normed spaces with a common
ambient vector space. The upper endpoint is specified as a subspace, so
no accidental zero-trace condition is imposed on a lower endpoint. -/

namespace CNSAV.Scale
open Set MeasureTheory Filter

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {r s d A C : ℝ}

/-- Endpoint measurements for a quadratic real interpolation couple.
The first norm is used only on the lower space. All applications check
membership before interpreting the integral as a Sobolev norm. -/
structure Couple (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  /-- Admissible trial vectors. -/
  high : Submodule ℝ V
  /-- Lower endpoint norm. -/
  lo : V → ℝ
  /-- Upper endpoint norm. -/
  hi : V → ℝ

namespace Couple
variable (L : Couple V) (x : V)

/-- Squared cost of one trial vector at length d. -/
noncomputable def cost (d : ℝ) (z : V) := L.lo (x-z)^2+d^2*L.hi z^2

/-- Squared K-functional as the infimum over all admissible splittings. -/
noncomputable def key (d : ℝ) := sInf (L.cost x d '' (L.high : Set V))

/-- Any trial in the upper space gives an upper bound. -/
theorem trial_le {z : V} (hz : z ∈ L.high) (d : ℝ) : L.key x d ≤ L.cost x d z := by
  refine csInf_le ⟨0,?_⟩ (mem_image_of_mem _ hz)
  rintro _ ⟨w,_,rfl⟩
  unfold cost
  positivity

/-- Uniform lower bounds pass to the infimum. -/
theorem lower (h : ∀ z ∈ L.high, C ≤ L.cost x d z) : C ≤ L.key x d := by
  refine le_csInf ⟨_,mem_image_of_mem _ L.high.zero_mem⟩ ?_
  rintro _ ⟨z,hz,rfl⟩
  exact h z hz

/-- Nonnegative squared K-functional. -/
theorem nonneg (d : ℝ) : 0 ≤ L.key x d :=
  L.lower x (fun _ _ => by unfold cost; positivity)

/-- The K-functional increases on positive lengths. -/
theorem mono (hs : 0 ≤ s) (hd : s ≤ d) : L.key x s ≤ L.key x d := by
  apply L.lower
  intro z hz
  exact (L.trial_le x hz s).trans (by unfold cost; gcongr)

/-- The weighted integrand for an interpolation norm. -/
noncomputable def integrand (r d : ℝ) := weight r d*L.key x d

/-- Measurability uses only monotonicity on the integration interval. -/
theorem measurable (r : ℝ) :
    AEStronglyMeasurable (L.integrand x r) (volume.restrict (Ioi 0)) := by
  have h : Monotone (fun d : ℝ => L.key x (max 0 d)) :=
    fun _ _ hs => L.mono x (le_max_left _ _) (max_le_max le_rfl hs)
  have hm : Measurable (weight r) := by unfold weight; fun_prop
  apply (hm.mul h.measurable).aestronglyMeasurable.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with d hd
  exact congrArg (fun y => weight r d*L.key x y) (max_eq_right (le_of_lt hd))

/-- Finiteness and an upper bound on the interpolation integral. -/
def Budget (r C : ℝ) := IntegrableOn (L.integrand x r) (Ioi 0) ∧
  (∫ d in Ioi (0:ℝ), L.integrand x r d) ≤ C^2

variable {L x} {U : Couple W} {y : W}

/-- Transfer an interpolation budget by exhibiting a comparison
splitting for every source splitting. The comparison may depend on d. -/
theorem Budget.transfer (b : L.Budget x r C) (ha : 0 < A)
    (compare : ∀ d : ℝ, 0 < d → ∀ z ∈ L.high,
      ∃ w ∈ U.high, U.cost y d w ≤ A^2*L.cost x d z) :
    U.Budget y r (A*C) := by
  have h (d : ℝ) (hd : 0 < d) : U.integrand y r d ≤ A^2*L.integrand x r d := by
    unfold integrand
    rw [mul_left_comm (A^2)]
    apply mul_le_mul_of_nonneg_left _ (weight_nonneg r hd)
    rw [← div_le_iff₀' (sq_pos_of_pos ha)]
    apply L.lower
    intro z hz
    obtain ⟨w,hw,hc⟩ := compare d hd z hz
    exact (div_le_iff₀' (sq_pos_of_pos ha)).mpr ((U.trial_le y hw d).trans hc)
  have hi : IntegrableOn (fun d => A^2*L.integrand x r d) (Ioi 0) := b.1.const_mul _
  have hu : IntegrableOn (U.integrand y r) (Ioi 0) := by
    apply Integrable.mono' hi (U.measurable y r)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with d hd
    rw [Real.norm_of_nonneg (show 0 ≤ U.integrand y r d from
      mul_nonneg (weight_nonneg r hd) (U.nonneg y d))]
    exact h d hd
  refine ⟨hu,(setIntegral_mono_on hu hi measurableSet_Ioi h).trans ?_⟩
  rw [integral_const_mul,mul_pow]
  exact mul_le_mul_of_nonneg_left b.2 (sq_nonneg _)

/-- Endpoint estimates with a common constant give the required
comparison of squared trial costs. -/
theorem cost_le {z : V} {w : W} (h₀ : 0 ≤ U.lo (y-w)) (h₁ : 0 ≤ U.hi w)
    (mass : U.lo (y-w) ≤ A*L.lo (x-z)) (high : U.hi w ≤ A*L.hi z) :
    U.cost y d w ≤ A^2*L.cost x d z := by
  unfold cost
  linarith only [pow_le_pow_left₀ h₀ mass 2,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₁ high 2) (sq_nonneg d)]

end Couple

end CNSAV.Scale
