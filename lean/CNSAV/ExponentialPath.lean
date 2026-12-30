import CNSAV.HeatTransfer
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! A differentiable operator path of every order for bounded real generators. -/

namespace CNSAV.Spatial
open Set Filter
open scoped RealInnerProductSpace Topology

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {K L P G : W →L[ℝ] W} {a t s δ C h : ℝ} {m n j : ℕ}
variable [CompleteSpace W]

/-- The jth derivative of the bounded-generator evolution. -/
noncomputable def exponentialJet (G : W →L[ℝ] W) (j : ℕ) (t : ℝ) :=
  G^j*NormedSpace.exp ℝ (t • G)

omit [CompleteSpace W] in
/-- The zeroth jet at the origin is the ambient identity. -/
theorem exponentialJet_zero (G : W →L[ℝ] W) :
    exponentialJet G 0 0=ContinuousLinearMap.id ℝ W := by
  rw [exponentialJet,pow_zero,zero_smul,NormedSpace.exp_zero,one_mul]
  rfl

/-- The series derivative is an operator-norm derivative. -/
theorem exponentialJet_deriv (G : W →L[ℝ] W) (j : ℕ) (t : ℝ) :
    HasDerivAt (exponentialJet G j) (exponentialJet G (j+1) t) t := by
  unfold exponentialJet
  rw [pow_succ,mul_assoc]
  exact (hasDerivAt_exp_smul_const' G t).const_mul _

/-- Differentiation on one ambient vector. -/
theorem exponentialJet_strong (G : W →L[ℝ] W) (j : ℕ) (x : W) (t : ℝ) :
    HasDerivAt (fun s => exponentialJet G j s x) (exponentialJet G (j+1) t x) t := by
  simpa only [map_zero,add_zero] using
    (exponentialJet_deriv G j t).clm_apply (hasDerivAt_const t x)

variable (eq : ∀ x, K (G x)= -x)
include eq

omit [CompleteSpace W] in
/-- Every derivative obeys the same equation in inverse form. -/
theorem exponentialJet_equation (j : ℕ) (x : W) (t : ℝ) :
    K (exponentialJet G (j+1) t x)= -exponentialJet G j t x := by
  rw [exponentialJet,pow_succ',mul_assoc,ContinuousLinearMap.mul_apply,eq]
  rfl

/-- The regularized heat path has no singularity at the origin. -/
noncomputable def exponentialHeat (eq : ∀ x, K (G x)= -x) :
    Heat K (ContinuousLinearMap.id ℝ W) where
  E := exponentialJet G 0
  first t x := exponentialJet G 1 t x
  second t x := exponentialJet G 2 t x
  zero := exponentialJet_zero G
  cont x := fun t _ => (exponentialJet_strong G 0 x t).continuousAt.continuousWithinAt
  d₁ x t _ := exponentialJet_strong G 0 x t
  d₂ x t _ := exponentialJet_strong G 1 x t
  d₃ x t _ := (exponentialJet_strong G 2 x t).differentiableAt
  ode x t _ := exponentialJet_equation eq 0 x t

end CNSAV.Spatial
