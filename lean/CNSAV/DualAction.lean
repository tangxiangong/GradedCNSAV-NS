import CNSAV.DualIntegral

/-! Riesz representation of the action of a rough load on a smoothed mass test. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : Plane → E} {v : Mass Ω E} {r C : ℝ} {L : Velocity Ω →ₗ[ℝ] Mass Ω E}

/-- The ambient mass vector representing a rough input paired
against the transformed test. This definition includes the adjoint
of the weak gradient and does not form a pointwise divergence. -/
def DualAction (L : Velocity Ω →ₗ[ℝ] Mass Ω E) (f : Plane → E) (z : Velocity Ω) :=
  ∀ x : Velocity Ω, ⟪z,x⟫=∫ a, ⟪f a,L x a⟫ ∂area Ω

/-- A represented load is unique in the full ambient space. -/
theorem DualAction.unique {y z : Velocity Ω} (a : DualAction L f y) (b : DualAction L f z) :
    y=z := ext_inner_right ℝ (fun x => (a x).trans (b x).symm)

/-- A bound on transformed unit tests both constructs the action and
proves its L² norm estimate, at the exact conjugate Lebesgue exponent. -/
theorem dual_action (hr : r ∈ Icc (0:ℝ) 2) (hf : MemLp f (index (2-r)) (area Ω))
    (hL : ∀ x, ‖x‖ ≤ 1 → L x ∈ finiteAt Ω E r ∧ normAt r (L x) ≤ C) :
    ∃ z, DualAction L f z ∧ ‖z‖ ≤ C*(eLpNorm f (index (2-r)) (area Ω)).toReal := by
  have h (x : Velocity Ω) := dual_integral hr hf (test_rescale hL x).1
  let a : Velocity Ω →ₗ[ℝ] ℝ :=
    { toFun x := ∫ b, ⟪f b,L x b⟫ ∂area Ω
      map_add' := by
        intro x y
        rw [map_add,← integral_add (h x).1 (h y).1]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add (L x) (L y)] with b hb
        rw [hb,Pi.add_apply,inner_add_right]
      map_smul' := by
        intro c x
        rw [map_smul,RingHom.id_apply,← integral_smul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c (L x)] with b hb
        rw [hb,Pi.smul_apply,real_inner_smul_right,smul_eq_mul] }
  let M := (eLpNorm f (index (2-r)) (area Ω)).toReal
  have hb (x : Velocity Ω) : ‖a x‖ ≤ C*M*‖x‖ := by
    refine (h x).2.trans ?_
    rw [mul_comm C M,mul_assoc]
    exact mul_le_mul_of_nonneg_left (test_rescale hL x).2 ENNReal.toReal_nonneg
  let A := a.mkContinuous _ hb
  let z := (InnerProductSpace.toDual ℝ (Velocity Ω)).symm A
  have hz : DualAction L f z := fun x =>
    InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := x) (y := A)
  have hC : 0 ≤ C := (normAt_nonneg _ _).trans
    (hL 0 (by simp)).2
  have hp : 0 ≤ M := ENNReal.toReal_nonneg
  refine ⟨z,hz,?_⟩
  change ‖(InnerProductSpace.toDual ℝ (Velocity Ω)).symm A‖ ≤ C*M
  rw [LinearIsometryEquiv.norm_map]
  exact ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC hp) hb

end CNSAV.Domain
