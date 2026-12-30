import CNSAV.ReferenceIntegral

/-! Kernel-checkable integer arithmetic for exact bivariate moments. -/

namespace CNSAV.Experiment
open FEM Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
variable {i j k m n : ℕ} {x y z : Plane} {r s t a b c : ℝ} {φ ψ : Plane → ℝ}
    {T : Triangle} {Ω : Polygon}

/-- An integer coefficient and the two nonnegative Cartesian exponents. -/
abbrev Term := ℤ × ℕ × ℕ

/-- The polynomial represented by a sparse sum of monomials. -/
noncomputable def evaluate : List Term → Plane → ℝ
  | [], _ => 0
  | (c,i,j)::p, x => (c:ℝ)*monomial i j x+evaluate p x

/-- Every represented polynomial is continuous. -/
theorem evaluate_continuous (p : List Term) : Continuous (evaluate p) := by
  induction p with
  | nil => exact continuous_const
  | cons a p ih => exact (continuous_const.mul (monomial_continuous _ _)).add ih

/-- Sparse expansion of a product, allowing repeated exponents. -/
def expand : List Term → List Term → List Term
  | [], _ => []
  | (c,i,j)::p, q => q.map (fun (d,m,n) => (c*d,i+m,j+n)) ++ expand p q

private theorem evaluate_append (p q : List Term) (x : Plane) :
    evaluate (p++q) x=evaluate p x+evaluate q x := by
  induction p with
  | nil => simp [evaluate]
  | cons a p ih => simp [evaluate,ih,add_assoc]

private theorem evaluate_shift (c : ℤ) (i j : ℕ) (q : List Term) (x : Plane) :
    evaluate (q.map fun (d,m,n) => (c*d,i+m,j+n)) x=(c:ℝ)*monomial i j x*evaluate q x := by
  induction q with
  | nil => simp [evaluate]
  | cons a q ih =>
    rcases a with ⟨d,m,n⟩
    simp only [List.map_cons,evaluate,ih,Int.cast_mul,monomial,pow_add]
    ring

/-- The expansion preserves values exactly at every point of the plane. -/
theorem evaluate_expand (p q : List Term) (x : Plane) :
    evaluate (expand p q) x=evaluate p x*evaluate q x := by
  induction p with
  | nil => simp [evaluate,expand]
  | cons a p ih =>
    rcases a with ⟨c,i,j⟩
    rw [expand,evaluate_append,evaluate_shift,ih,evaluate,add_mul]

/-- The common denominator for degree at most `d` is `(d+2)!`. -/
def denominator (d : ℕ) := (d+2).factorial

/-- Accumulated integer numerator at this fixed denominator. -/
def numerator (d : ℕ) : List Term → ℤ
  | [] => 0
  | (c,i,j)::p => c*(i.factorial*j.factorial*(denominator d / denominator (i+j)) : ℕ)+
      numerator d p

/-- A degree check on every term, used to justify exact division. -/
def fits (d : ℕ) (p : List Term) : Bool :=
  p.all (fun (_,i,j) => decide (i+j ≤ d))

/-- Under the checked degree bound the integer sum divided by
the common factorial is the actual Lebesgue integral. -/
theorem evaluate_integral (d : ℕ) (p : List Term) (hp : fits d p=true) :
    (∫ x in interior reference, evaluate p x)=(numerator d p:ℝ)/denominator d := by
  induction p with
  | nil => simp [evaluate,numerator]
  | cons a p ih =>
    rcases a with ⟨c,i,j⟩
    simp only [fits,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hp
    have hd : denominator (i+j) ∣ denominator d :=
      Nat.factorial_dvd_factorial (Nat.add_le_add_right hp.1 2)
    have hn : (denominator (i+j):ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hD : (denominator d:ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hu := ((monomial_continuous i j).continuousOn.integrableOn_compact
      (μ := volume) compact_reference).mono_set interior_subset
    have hv := ((evaluate_continuous p).continuousOn.integrableOn_compact
      (μ := volume) compact_reference).mono_set interior_subset
    simp only [evaluate,numerator]
    rw [integral_add (hu.const_mul _) hv,integral_const_mul,monomial_integral,ih hp.2]
    rw [Int.cast_add,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,Nat.cast_mul,Nat.cast_div hd hn]
    change (c:ℝ)*(_/(denominator (i+j):ℝ))+_=_
    field_simp

end CNSAV.Experiment
