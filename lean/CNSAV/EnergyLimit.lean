import CNSAV.EnergyResolver
import CNSAV.UniformOperators

/-! Strong convergence of the regularized tests in the energy norm, and of their embedded images for rough mass data. -/

namespace CNSAV.Domain
open Spatial MeasureTheory Filter Set Metric
open scoped RealInnerProductSpace ENNReal Topology

namespace Energy
variable {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T t s δ : ℝ} {n : ℕ}
variable (J : V →L[ℝ] H)
variable (q : Shifts (gram J) (ContinuousLinearMap.id ℝ V))

include q

/-- The resolvent applied to a represented load differs from the
identity by a multiple of the same regularized operator. -/
theorem increment (n : ℕ) (v : V) :
    solve J q n (gram J v)-v= -(q.step n • solve J q n v) := by
  have he : solve J q n (gram J v)+q.step n • solve J q n v=v := by
    apply ext_inner_right ℝ
    intro w
    rw [inner_add_left,real_inner_smul_left,symmetric,symmetric,gram_pair,
      real_inner_comm _ (J v),real_inner_comm _ v,solve_test,real_inner_comm]
  rw [sub_eq_iff_eq_add,neg_add_eq_sub]
  exact eq_sub_iff_add_eq.mpr he

/-- Strong convergence in V uses the dense range of the Gram operator
and the common contraction bound in that norm. -/
theorem energy_limit (v : V) : Tendsto (fun n => solve J q n (gram J v)) atTop (𝓝 v) := by
  have hh : v ∈ closure (Set.range (gram J)) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨w,hw⟩ := q.inverse.approximation v hε
    exact ⟨_,⟨w,rfl⟩,by rw [dist_eq_norm]; exact hw⟩
  refine closed_convergence (A := fun n => (solve J q n).comp (gram J))
    (B := ContinuousLinearMap.id ℝ _) (C := 1) (fun n =>
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
        rw [one_mul]; exact (estimate J q n y).1) ?_ hh
  rintro _ ⟨y,rfl⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht := q.small.mul_const ‖y‖
  rw [zero_mul] at ht
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
  change ‖solve J q n (gram J (gram J y))-gram J y‖ ≤ _
  rw [increment,norm_neg,norm_smul,Real.norm_of_nonneg (q.pos n).le]
  exact mul_le_mul_of_nonneg_left (estimate J q n y).1 (q.pos n).le

/-- Mass convergence at endpoints requires only membership in the
closure of the embedded energy space. -/
theorem mass_limit {x : H} (hx : x ∈ closure (Set.range J)) :
    Tendsto (fun n => J (solve J q n (J.adjoint x))) atTop (𝓝 x) := by
  refine closed_convergence (A := fun n => J.comp ((solve J q n).comp J.adjoint))
    (B := ContinuousLinearMap.id ℝ _) (C := 1) (fun n =>
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
        rw [one_mul]; exact mass_bound J q n y) ?_ hx
  rintro _ ⟨y,rfl⟩
  exact (J.continuous.tendsto y).comp (energy_limit J q y)

end Energy

end CNSAV.Domain
