import CNSAV.Polygon
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Chebyshev

/-! Summing fractional seminorms of zero extensions. At a pair of
points at most two disjoint element contributions can be nonzero,
independently of the number and arrangement of the triangles. -/

namespace CNSAV.FEM
open Set MeasureTheory
open scoped BigOperators

variable {Y : Type*} [NormedAddCommGroup Y] {r h A : ℝ} {n : ℕ}

/-- Two-point density of the squared fractional seminorm on the plane.
The diagonal has value zero. -/
noncomputable def differences (r : ℝ) (v : Plane → Y) (p : Plane × Plane) :=
  ‖v p.1-v p.2‖^2/‖p.1-p.2‖^(2+2*r)

/-- Squared Slobodeckij seminorm, always used with integrability
of its nonnegative density. -/
noncomputable def seminormSq (r : ℝ) (v : Plane → Y) :=
  ∫ p, differences r v p

/-- A field reconstructed from its finitely many element extensions. -/
noncomputable def assemble (u : Fin n → Plane → Y) (x : Plane) := ∑ i, u i x

/-- At most one extension is nonzero at a given point. -/
def Separate (u : Fin n → Plane → Y) :=
  ∀ (x : Plane) (i j), u i x ≠ 0 → u j x ≠ 0 → i=j

variable {u : Fin n → Plane → Y}

/-- The two-point estimate before division by the kernel. -/
theorem Separate.pair (a : Separate u) (x y : Plane) :
    ‖assemble u x-assemble u y‖^2 ≤ 2*∑ i, ‖u i x-u i y‖^2 := by
  classical
  let s (z : Plane) := Finset.univ.filter (fun i => u i z ≠ 0)
  have hs (z : Plane) : (s z).card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro i j hi hj
    exact a z i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  let p := s x ∪ s y
  have hp : p.card ≤ 2 :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add (hs x) (hs y))
  have hh : assemble u x-assemble u y=∑ i ∈ p, (u i x-u i y) := by
    rw [assemble,assemble,← Finset.sum_sub_distrib]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro i _ hi
    simp only [p,s,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,
      not_or,not_not] at hi
    rw [hi.1,hi.2,sub_zero]
  rw [hh]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  apply sq_sum_le_card_mul_sum_sq.trans
  refine mul_le_mul (by exact_mod_cast hp) ?_ (by positivity) (by norm_num)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ p) (fun _ _ _ => sq_nonneg _)

/-- The pointwise two-point estimate with the fractional kernel. -/
theorem Separate.difference (a : Separate u) (r : ℝ) (p : Plane × Plane) :
    differences r (assemble u) p ≤ 2*∑ i, differences r (u i) p := by
  simp only [differences,← Finset.sum_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (a.pair p.1 p.2) (by positivity)

variable [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]

/-- Measurability of the fractional integrand of a measurable representative. -/
theorem differences_measurable {v : Plane → Y} (hv : Measurable v) (r : ℝ) :
    Measurable (differences r v) := by
  unfold differences
  fun_prop

/-- The global seminorm is bounded by twice the sum of the element
seminorms. In particular the global density is integrable. -/
theorem Separate.integral (a : Separate u) (hm : ∀ i, Measurable (u i))
    (hi : ∀ i, Integrable (differences r (u i))) :
    Integrable (differences r (assemble u)) ∧
    seminormSq r (assemble u) ≤ 2*∑ i, seminormSq r (u i) := by
  have h₁ : Integrable (fun p => 2*∑ i, differences r (u i) p) :=
    (integrable_finset_sum _ (fun i _ => hi i)).const_mul _
  have h₂ : Measurable (assemble u) := by unfold assemble; fun_prop
  have h₃ : Integrable (differences r (assemble u)) := by
    apply h₁.mono' (differences_measurable h₂ r).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun p => by
      rw [Real.norm_of_nonneg (show 0 ≤ differences r (assemble u) p by unfold differences; positivity)]
      exact a.difference r p
  refine ⟨h₃,(integral_mono h₃ h₁ (a.difference r)).trans_eq ?_⟩
  rw [integral_const_mul,integral_finset_sum _ (fun i _ => hi i)]
  rfl

end CNSAV.FEM
