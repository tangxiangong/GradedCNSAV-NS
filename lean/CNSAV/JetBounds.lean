import CNSAV.Jet
import CNSAV.IntegralEnergy

/-! Mesh-independent energy induction. At order j the coefficient in the
mass test uses the integrated costs of strictly lower orders. The second
test may additionally use the integral of the current gradient. -/

namespace CNSAV.Paper.Flow
open Finset Set MeasureTheory
open scoped RealInnerProductSpace

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {u₀ : V} {u : ℝ → V}

/-- Spatial estimates at arbitrary arguments, prior to inserting a solution.
The powers remove square roots from the two Young inequalities. -/
structure Products (J : H ≃L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] V) (K : ℝ) : Prop where
  /-- A fixed nonnegative upper coefficient. -/
  nonneg : 0 ≤ K
  /-- The two L⁴ embeddings and integration by parts. -/
  weak : ∀ a b v, ⟪B a b,v⟫^4 ≤
    K*‖a‖^2*‖J.symm a‖^2*‖b‖^2*‖J.symm b‖^2*(‖J.symm v‖^2)^2
  /-- Hölder's inequality with the discrete supremum norm estimate. -/
  strong : ∀ a b, ‖B a b‖^2 ≤ K*‖a‖*‖stokesOperator J a‖*‖J.symm b‖^2

/-- Total density of already integrated costs for orders below j. -/
noncomputable def lowerCost (J : H ≃L[ℝ] V) (u : ℝ → V) (j : ℕ) (s : ℝ) :=
  ∑ k ∈ range j, (gradSq J u k s+diss J u k s)

/-- Uniform induction statement on the full interval. The same number
controls each lower derivative and the integral of their total density. -/
structure Bounds (J : H ≃L[ℝ] V) (u : ℝ → V) (j : ℕ) (T M : ℝ) : Prop where
  /-- Normalization of the majorant. -/
  one : 1 ≤ M
  /-- Pointwise mass bound. -/
  mass : ∀ k < j, ∀ t ∈ Icc 0 T, massSq u k t ≤ M
  /-- Pointwise weighted gradient bound. -/
  grad : ∀ k < j, ∀ t ∈ Icc 0 T, t * gradSq J u k t ≤ M
  /-- Time integrals of the gradient, Stokes image and next derivative. -/
  total : ∀ t ∈ Icc 0 T, (∫ s in (0:ℝ)..t, lowerCost J u j s) ≤ M

variable {j k : ℕ} {t T K M : ℝ}

omit [CompleteSpace H] [CompleteSpace V] in
/-- Each gradient density is nonnegative, including the unweighted order zero. -/
theorem grad_nonneg (J : H ≃L[ℝ] V) (u : ℝ → V) (j : ℕ) (t : ℝ) :
    0 ≤ gradSq J u j t := sq_nonneg _

/-- The density of the higher-order test is nonnegative at forward times. -/
theorem diss_nonneg (J : H ≃L[ℝ] V) (u : ℝ → V) (j : ℕ) (ht : 0 ≤ t) :
    0 ≤ diss J u j t := mul_nonneg ht (by positivity)

/-- Positivity of the sum of all lower-order costs. -/
theorem cost_nonneg (J : H ≃L[ℝ] V) (u : ℝ → V) (j : ℕ) (ht : 0 ≤ t) :
    0 ≤ lowerCost J u j t :=
  sum_nonneg fun k _ => add_nonneg (grad_nonneg J u k t) (diss_nonneg J u k ht)

/-- Each strictly earlier order can spend at most the total density. -/
theorem cost_component (J : H ≃L[ℝ] V) (u : ℝ → V) (h : k < j) (ht : 0 ≤ t) :
    gradSq J u k t ≤ lowerCost J u j t ∧ diss J u k t ≤ lowerCost J u j t := by
  have a := grad_nonneg J u k t
  have b := diss_nonneg J u k ht
  have sub : gradSq J u k t+diss J u k t ≤ lowerCost J u j t :=
    single_le_sum (f := fun i => gradSq J u i t+diss J u i t)
      (fun i _ => add_nonneg (grad_nonneg J u i t) (diss_nonneg J u i ht)) (mem_range.mpr h)
  exact ⟨(le_add_of_nonneg_right b).trans sub,(le_add_of_nonneg_left a).trans sub⟩

private theorem current_grad (J : H ≃L[ℝ] V) (u : ℝ → V) (ht : 0 ≤ t) (h : k ≤ j) :
    gradSq J u k t ≤ gradSq J u j t + lowerCost J u j t := by
  rcases h.eq_or_lt with rfl|hk
  · exact le_add_of_nonneg_right (cost_nonneg _ _ _ ht)
  · exact (cost_component J u hk ht).1.trans (le_add_of_nonneg_left (grad_nonneg _ _ _ _))

/-- The derivative of the time weight in the mass test is paid for by
the previous time derivative integral. The case j = 0 costs nothing. -/
theorem weight_source (J : H ≃L[ℝ] V) (u : ℝ → V) (j : ℕ) (ht : 0 < t) :
    2*j/t * massSq u j t ≤ 2*j*lowerCost J u j t := by
  cases j with
  | zero => simp
  | succ j =>
    have h := (cost_component J u (Nat.lt_succ_self j) ht.le).2
    have hm : massSq u (j+1) t/t = t*‖rate u j t‖^2 := by
      simp only [massSq,rate,jet,pow_succ',mul_smul,norm_smul,Real.norm_eq_abs,
        abs_of_pos ht,mul_pow]
      field_simp
    rw [div_mul_eq_mul_div,mul_div_assoc,hm]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (sq_nonneg _)) ht.le).trans h) (by positivity)

/-- Sum of binomial coefficients. This depends only on the derivative order. -/
noncomputable def weightSum (j : ℕ) := ∑ k ∈ range (j+1), (j.choose k : ℝ)

/-- Choose a single product bounding a binomial sum in any normed space. -/
theorem maximal_term {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : ℕ) (v : ℕ → E) :
    ∃ k ≤ j, ‖∑ i ∈ range (j+1), (j.choose i : ℝ) • v i‖ ≤ weightSum j * ‖v k‖ := by
  obtain ⟨k,hk,h⟩ := exists_max_image (range (j+1)) (fun i => ‖v i‖)
    ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  refine ⟨k,Nat.le_of_lt_succ (mem_range.mp hk),(norm_sum_le _ _).trans ?_⟩
  rw [weightSum,sum_mul]
  apply sum_le_sum
  intro i hi
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (h i hi) (Nat.cast_nonneg _)

private theorem fourth_young {x g A C : ℝ} (hg : 0 ≤ g)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (h : x^4 ≤ C*A*(g+A)^3) :
    x ≤ g+(1+C)*A := by
  rcases le_or_gt x (g+A) with he|he
  · linarith only [he,mul_nonneg hC hA]
  have hx' := (add_nonneg hg hA).trans_lt he
  have hh := h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he.le 3)
    (mul_nonneg hC hA))
  have b : x ≤ C*A := le_of_mul_le_mul_right (by linarith only [hh]) (pow_pos hx' 3)
  linarith only [hg,hA,b]

/-- A coefficient for the mass test expressed only in terms of previous
uniform estimates, the spatial constant and the order. -/
noncomputable def massFactor (j : ℕ) (K M : ℝ) :=
  2*j+1+(2*weightSum j)^4*K*M^2

variable (f : Flow J B u₀ u) (prod : Products J B K) (old : Bounds J u j T M)
include f

/-- The summed cost of all lower orders is continuous for each fixed space. -/
theorem cost_cont (j : ℕ) : Continuous (lowerCost J u j) :=
  continuous_finset_sum _ fun k _ => (f.densities k).2.1.add (f.densities k).2.2

include prod old in
/-- In the mass test the first end product vanishes. All remaining products
have a strictly lower-order transported factor. -/
theorem weak_load (ht : t ∈ Icc 0 T) :
    2*⟪rate u j t,jet u j t⟫+2*gradSq J u j t ≤
      gradSq J u j t+(1+(2*weightSum j)^4*K*M^2)*lowerCost J u j t*(1+massSq u j t) := by
  let g := gradSq J u j t
  let y := massSq u j t
  let S := lowerCost J u j t
  let A := S*(1+y)
  let a k := ⟪B (jet u k t) (jet u (j-k) t),jet u j t⟫
  have hg : 0 ≤ g := grad_nonneg _ _ _ _
  have hy : 0 ≤ y := sq_nonneg _
  have hS : 0 ≤ S := cost_nonneg _ _ _ ht.1
  have hA : 0 ≤ A := by unfold A; positivity
  have hSA : S ≤ A := le_mul_of_one_le_right hS (by linarith)
  have hK := prod.nonneg
  have hM := old.one
  have hM₀ : 0 ≤ M := by linarith
  have b (k : ℕ) (hk : k ≤ j) : a k ^ 4 ≤ K*M^2*A*(g+A)^3 := by
    by_cases hz : k = 0
    · simp only [a,hz,Nat.sub_zero,f.skew,zero_pow (by decide : 4 ≠ 0)]
      positivity
    have hl : j-k < j := by omega
    have hm : massSq u k t ≤ M*(1+y) := by
      rcases hk.eq_or_lt with rfl|hk'
      · change y ≤ _
        nlinarith
      · exact (old.mass k hk' t ht).trans (le_mul_of_one_le_right hM₀ (by linarith))
    have hgk := (current_grad J u ht.1 hk).trans
      (add_le_add_left hSA g)
    have hgl := (cost_component J u hl ht.1).1
    have h := prod.weak (jet u k t) (jet u (j-k) t) (jet u j t)
    change a k^4 ≤ K*massSq u k t*gradSq J u k t*massSq u (j-k) t*gradSq J u (j-k) t*g^2 at h
    apply h.trans
    have h₁ := mul_le_mul_of_nonneg_left hm hK
    have h₂ := mul_le_mul h₁ hgk (grad_nonneg _ _ _ _) (by positivity)
    have h₃ := mul_le_mul h₂ (old.mass _ hl t ht) (sq_nonneg _) (by positivity)
    have h₄ := mul_le_mul h₃ hgl (grad_nonneg _ _ _ _) (by positivity)
    apply (mul_le_mul h₄ (pow_le_pow_left₀ hg (le_add_of_nonneg_right hA) 2)
      (sq_nonneg _) (by positivity)).trans_eq
    change K*(M*(1+y))*(g+A)*M*S*(g+A)^2=_
    unfold A
    ring
  obtain ⟨k,hk,maximal⟩ := maximal_term j a
  have h := congrArg (fun v => ⟪v,jet u j t⟫) (f.scaled_equation j t)
  simp only [inner_add_left,stokesOperator_energy,inner_neg_left,sum_inner,
    real_inner_smul_left] at h
  let x := ∑ i ∈ range (j+1), (j.choose i : ℝ) • a i
  change ⟪rate u j t,jet u j t⟫+g= -x at h
  have bw : 0 ≤ weightSum j := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h₁ : (2*‖x‖)^4 ≤ (2*weightSum j)^4*K*M^2*A*(g+A)^3 := by
    apply (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left maximal
      (by norm_num : (0:ℝ) ≤ 2)) 4).trans
    rw [← mul_assoc,mul_pow,Real.norm_eq_abs,Even.pow_abs (by decide : Even 4)]
    exact (mul_le_mul_of_nonneg_left (b k hk) (by positivity)).trans_eq (by ring)
  have h₂ := fourth_young hg hA (by positivity) h₁
  have h₃ : -x ≤ ‖x‖ := by rw [Real.norm_eq_abs]; exact neg_le_abs x
  change 2*⟪rate u j t,jet u j t⟫+2*g ≤ g+_*S*(1+y)
  unfold A at h₂
  linarith only [h,h₂,h₃]

end CNSAV.Paper.Flow
