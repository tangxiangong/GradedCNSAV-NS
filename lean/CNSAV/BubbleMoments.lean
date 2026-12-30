import CNSAV.AlternatingBubble

/-! Exact normalization and quadratic orthogonality on the unit triangle. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
variable {i j k m n : ℕ} {x y z : Plane} {r s t a b c : ℝ} {φ ψ : Plane → ℝ}
    {T : Triangle} {Ω : Polygon}

private theorem product_integral (p q : List Term) (d : ℕ)
    (h : fits d (expand p q)=true) :
    (∫ z in interior reference, evaluate p z*evaluate q z)=
      (numerator d (expand p q):ℝ)/denominator d := by
  simp_rw [← evaluate_expand]
  exact evaluate_integral _ _ h

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
/-- Exact entries of the integrated gradient outer product,
using the same common denominator 12! for all three. -/
theorem gradient_moments :
    (∫ z in interior reference, evaluate dxTerms z*evaluate dxTerms z)=1/103950 ∧
    (∫ z in interior reference, evaluate dxTerms z*evaluate dyTerms z)=1/207900 ∧
    (∫ z in interior reference, evaluate dyTerms z*evaluate dyTerms z)=1/103950 := by
  have hx : numerator 10 (expand dxTerms dxTerms)=4608 := by decide +kernel
  have hy : numerator 10 (expand dyTerms dyTerms)=4608 := by decide +kernel
  have hm : numerator 10 (expand dxTerms dyTerms)=2304 := by decide +kernel
  rw [product_integral _ _ 10 (by decide +kernel),product_integral _ _ 10 (by decide +kernel),
    product_integral _ _ 10 (by decide +kernel),hx,hm,hy]
  norm_num [denominator,Nat.factorial]

/-- Exact cancellation of all six scalar moments against total
degree two. This uses no floating-point zero test. -/
theorem bubble_monomial (i j : ℕ) (h : i+j ≤ 2) :
    (∫ z in interior reference, alternating z*monomial i j z)=0 := by
  have he (x : Plane) : monomial i j x=evaluate [(1,i,j)] x := by simp [evaluate]
  have hh : fits 8 (expand bubbleTerms [(1,i,j)])=true ∧
      numerator 8 (expand bubbleTerms [(1,i,j)])=0 := by
    have hi : i ≤ 2 := by omega
    have hj : j ≤ 2 := by omega
    interval_cases i <;> interval_cases j <;> first | omega | decide +kernel
  simp_rw [bubble_expansion,he]
  rw [product_integral _ _ _ hh.1,hh.2,Int.cast_zero,zero_div]

end CNSAV.Experiment
