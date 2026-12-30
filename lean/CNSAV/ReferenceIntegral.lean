import CNSAV.PlaneFubini
import CNSAV.IntegerBeta

/-! Monomial moments on the reference triangle, including all degrees used by the quadrature checks. -/

namespace CNSAV.FEM
open Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology
variable {i j m n : ℕ} {x y a b : ℝ} {φ ψ : Plane → ℝ} {T : Triangle}

/-- Polynomial monomials in physical Cartesian coordinates. -/
noncomputable def monomial (a b : ℕ) (z : Plane) := z 0^a*z 1^b

/-- Continuity of the monomials including on the closed simplex. -/
theorem monomial_continuous (a b : ℕ) : Continuous (monomial a b) :=
  (((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).pow a).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.pow b)

/-- Integral over an open interval as an oriented integral for ordered endpoints. -/
theorem open_integral (f : ℝ → ℝ) (h : a ≤ b) :
    (∫ x in Ioo a b, f x)=∫ x in a..b, f x := by
  rw [intervalIntegral.integral_of_le h,integral_Ioc_eq_integral_Ioo]

/-- The exact area-weighted moment of a Cartesian monomial of arbitrary degree. -/
theorem monomial_integral (a b : ℕ) :
    (∫ z in interior reference, monomial a b z)=
      (a.factorial:ℝ)*b.factorial/(a+b+2).factorial := by
  have he (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      (∫ y in Ioo (0:ℝ) (1-x), monomial a b (slice 1 x y))=
        (x^a*(1-x)^(b+1))/((b:ℝ)+1) := by
    change (∫ y in Ioo (0:ℝ) (1-x), x^a*y^b)=_
    rw [open_integral _ (sub_nonneg.mpr hx.2.le),intervalIntegral.integral_const_mul,
      integral_pow,zero_pow (Nat.succ_ne_zero _),sub_zero,mul_div_assoc]
  rw [reference_slices (monomial_continuous a b) 1,
    setIntegral_congr_fun measurableSet_Ioo he,integral_div,open_integral _ zero_le_one,
    integer_beta,show a+(b+1)+1=a+b+2 by omega,Nat.factorial_succ b]
  push_cast
  field_simp

end CNSAV.FEM
