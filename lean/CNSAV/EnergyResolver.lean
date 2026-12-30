import CNSAV.InitialProjection

/-! Positive symmetric regularizers for testing an energy-space derivative against a mass-continuous trajectory. -/

namespace CNSAV.Domain
open Spatial MeasureTheory Filter Set Metric
open scoped RealInnerProductSpace ENNReal Topology

namespace Energy
variable {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T t s δ : ℝ} {n : ℕ}
variable (J : V →L[ℝ] H)

/-- The mass form represented in the test norm. -/
noncomputable def gram := J.adjoint.comp J

/-- Identity for the represented mass form on V. -/
theorem gram_pair (v w : V) : ⟪gram J v,w⟫=⟪J v,J w⟫ :=
  J.adjoint_inner_left _ _

/-- The continuous inclusion has no kernel. -/
theorem gram_inverse (hinj : Function.Injective J) : Inverse (gram J) (ContinuousLinearMap.id ℝ _) := by
  refine ⟨fun _ _ => rfl,fun _ => rfl,?_,?_,fun _ => rfl,?_⟩
  · intro v w
    rw [gram_pair,real_inner_comm _ v,gram_pair,real_inner_comm]
  · intro v
    rw [gram_pair,real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  · intro v h
    have hv := gram_pair J v v
    rw [h,inner_zero_left,real_inner_self_eq_norm_sq] at hv
    have hz := norm_eq_zero.mp (sq_eq_zero_iff.mp hv.symm)
    exact hinj (hz.trans (map_zero J).symm)

variable (q : Shifts (gram J) (ContinuousLinearMap.id ℝ V))

/-- Invert the sum of the mass form and a small multiple of the
Dirichlet form. The input is represented in the Riesz coordinates of V. -/
noncomputable def solve (n : ℕ) := -q.gen n

/-- Weak equation for the regularized test. -/
theorem solve_test (n : ℕ) (v w : V) :
    ⟪J (solve J q n v),J w⟫+q.step n*⟪solve J q n v,w⟫=⟪v,w⟫ := by
  have h : shifted (gram J) (q.step n) (solve J q n v)=v := by
    rw [solve,ContinuousLinearMap.neg_apply,map_neg,q.eq,neg_neg]
  have e := congrArg (fun z => ⟪z,w⟫) h
  simpa only [shifted_apply,inner_add_left,real_inner_smul_left,gram_pair] using e

/-- Symmetry in the dual coordinates allows the integrated product rule. -/
theorem symmetric (n : ℕ) (v w : V) : ⟪solve J q n v,w⟫=⟪v,solve J q n w⟫ := by
  have h := solve_test J q n w (solve J q n v)
  rw [real_inner_comm (J (solve J q n v)),real_inner_comm (solve J q n v),
    real_inner_comm (solve J q n v) w] at h
  exact h.symm.trans (solve_test J q n v (solve J q n w))

/-- Testing the resolvent by itself gives contractivity in mass. -/
theorem mass_bound (n : ℕ) (x : H) :
    ‖J (solve J q n (J.adjoint x))‖ ≤ ‖x‖ := by
  let z := solve J q n (J.adjoint x)
  have h := solve_test J q n (J.adjoint x) z
  rw [ContinuousLinearMap.adjoint_inner_left] at h
  change ⟪J z,J z⟫+q.step n*⟪z,z⟫=⟪x,J z⟫ at h
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
  change ‖J z‖ ≤ _
  nlinarith only [h,norm_nonneg x,norm_nonneg (J z),real_inner_le_norm x (J z),
    mul_nonneg (q.pos n).le (sq_nonneg ‖z‖)]

/-- Testing by the error gives contractivity in V and a quantitative
mass approximation estimate for every argument in V. -/
theorem estimate (n : ℕ) (v : V) :
    ‖solve J q n (gram J v)‖ ≤ ‖v‖ ∧
    ‖J (solve J q n (gram J v))-J v‖^2 ≤ q.step n*‖v‖^2 := by
  let z := solve J q n (gram J v)
  have h := solve_test J q n (gram J v) (z-v)
  rw [gram_pair] at h
  change ⟪J z,J (z-v)⟫+q.step n*⟪z,z-v⟫=⟪J v,J (z-v)⟫ at h
  have he : ‖J z-J v‖^2+q.step n*(‖z‖^2-⟪z,v⟫)=0 := by
    rw [← real_inner_self_eq_norm_sq,inner_sub_left]
    rw [map_sub,inner_sub_right z,real_inner_self_eq_norm_sq] at h
    linarith only [h]
  have hp := q.pos n
  have hb : ‖z‖^2 ≤ ⟪z,v⟫ := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [he,sq_nonneg ‖J z-J v‖]
  have hz : ‖z‖ ≤ ‖v‖ := by
    nlinarith only [hb,real_inner_le_norm z v,norm_nonneg z,norm_nonneg v]
  have hc := (real_inner_le_norm z v).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _))
  refine ⟨hz,?_⟩
  change ‖J z-J v‖^2 ≤ _
  nlinarith only [he,mul_le_mul_of_nonneg_left hc hp.le,mul_nonneg hp.le (sq_nonneg ‖z‖)]

end Energy

end CNSAV.Domain
