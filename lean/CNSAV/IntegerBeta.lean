import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! The univariate beta integral at integer arguments by integration by parts. -/

namespace CNSAV.FEM
open Set MeasureTheory

private theorem beta_step (m n : ℕ) :
    ((n:ℝ)+1)*(∫ x in (0:ℝ)..1, x^(m+1)*(1-x)^n)=
    ((m:ℝ)+1)*(∫ x in (0:ℝ)..1, x^m*(1-x)^(n+1)) := by
  let u (x : ℝ) := x^(m+1)
  let v (x : ℝ) := (1-x)^(n+1)
  let du (x : ℝ) := ((m:ℝ)+1)*x^m
  let dv (x : ℝ) := -(((n:ℝ)+1)*(1-x)^n)
  have hu (x : ℝ) : HasDerivAt u (du x) x := by
    simpa [u,du] using (hasDerivAt_id' x).pow (m+1)
  have hv (x : ℝ) : HasDerivAt v (dv x) x := by
    simpa [v,dv] using ((hasDerivAt_id' x).const_sub 1).fun_pow (n+1)
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := 0) (b := 1) (show Continuous u by unfold u; fun_prop).continuousOn
    (show Continuous v by unfold v; fun_prop).continuousOn (fun x _ => hu x) (fun x _ => hv x)
    ((show Continuous du by unfold du; fun_prop).intervalIntegrable _ _)
    ((show Continuous dv by unfold dv; fun_prop).intervalIntegrable _ _)
  have h₁ (x) : u x*dv x= -((n:ℝ)+1)*(x^(m+1)*(1-x)^n) := by unfold u dv; ring
  have h₂ (x) : du x*v x=((m:ℝ)+1)*(x^m*(1-x)^(n+1)) := by unfold du v; ring
  simp_rw [h₁,h₂,intervalIntegral.integral_const_mul] at h
  rw [neg_mul] at h
  simpa [u,v] using h

/-- Integer beta integral on [0,1], with both endpoints harmless
even when an exponent vanishes. -/
theorem integer_beta (m n : ℕ) :
    (∫ x in (0:ℝ)..1, x^m*(1-x)^n)=
      (m.factorial:ℝ)*n.factorial/(m+n+1).factorial := by
  induction m generalizing n with
  | zero =>
    simp only [pow_zero,one_mul]
    rw [intervalIntegral.integral_comp_sub_left (fun x => x^n) 1,sub_self,sub_zero,
      integral_pow,zero_add,Nat.factorial_succ]
    simp
    field_simp
  | succ m ih =>
    have h := beta_step m n
    rw [ih,Nat.factorial_succ,show m+(n+1)=m.succ+n by omega] at h
    rw [Nat.factorial_succ]
    push_cast at h ⊢
    apply mul_left_cancel₀ (by positivity : (n:ℝ)+1 ≠ 0)
    rw [h]
    ring

end CNSAV.FEM
