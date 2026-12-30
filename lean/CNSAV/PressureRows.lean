import CNSAV.DualPressure
import CNSAV.MixedSupremum

/-! Assembling the two scalar Dirichlet rows and reducing the divergence lower bound to conjugate fields. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {x y z c : Plane} {φ : Plane → ℝ} {f : Plane → Plane}
    {s t a C : ℝ} {p q : Scalar Ω} {u v : Velocity Ω} {B : Radii Ω}
variable {w z₀ : Scalar Ω} {i j : Fin 2} {ψ : Plane → ℝ}
    {R M D L K t₀ b d r : ℝ} {X Y : Whole ℝ} {S : Set Plane}
namespace Conjugacy

/-- Trial velocity whose two components are the scalar row solutions. -/
noncomputable def trial (p w : Scalar Ω) : Velocity Ω :=
  insertField Ω (0 : Fin 2) p+insertField Ω (1 : Fin 2) w

/-- The assembled test has both homogeneous traces. -/
theorem trial_dir (hp : p ∈ scalarFirst Ω true) (hw : w ∈ scalarFirst Ω true) :
    trial p w ∈ dir Ω :=
  (dir Ω).add_mem ⟨_,(scalar_trace hp).insert 0⟩ ⟨_,(scalar_trace hw).insert 1⟩

/-- The trace of the physical weak derivative of the trial. -/
theorem trial_div (hp : p ∈ scalarFirst Ω true) (hw : w ∈ scalarFirst Ω true) :
    divergence Ω (trial p w)=part 0 p+part 1 w := by
  have he := (vectorGradient Ω false).eval ((scalar_trace hp).insert 0).interior
  have hf := (vectorGradient Ω false).eval ((scalar_trace hw).insert 1).interior
  simp [divergence,trace,trial,grad,map_add,he,hf,coord_assemble,part]

/-- The energy of the trial is exactly the pressure pairing. -/
theorem trial_energy (hp : Row q 0 p) (hw : Row q 1 w) :
    ‖grad Ω (trial p w)‖^2=⟪divergence Ω (trial p w),q⟫ := by
  rw [(gradient_rows (trial_dir hp.1 hw.1)).2,trial_div hp.1 hw.1,real_inner_comm,inner_add_right,
    ← hp.2 p hp.1,← hw.2 w hw.1,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    Fin.sum_univ_two]
  simp [trial,coord_insert]

/-- Bound the conjugate field in the gradient seminorm. -/
theorem trial_rotation (hp : p ∈ scalarFirst Ω true) (hw : w ∈ scalarFirst Ω true) :
    ‖part 1 p-part 0 w‖ ≤ 2*‖grad Ω (trial p w)‖ := by
  have h := (gradient_rows (trial_dir hp hw)).2
  simp [trial,coord_insert] at h
  apply (norm_sub_le _ _).trans
  refine (add_le_add (coord_mass (gradQ Ω p) (1 : Fin 2))
    (coord_mass (gradQ Ω w) (0 : Fin 2))).trans ?_
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,trial,map_add,h]
  nlinarith only [sq_nonneg (‖gradQ Ω p‖-‖gradQ Ω w‖),sq_nonneg ‖gradQ Ω p‖,sq_nonneg ‖gradQ Ω w‖]

/-- Divergences of no-slip velocities have zero mean. -/
theorem normalized_div (hu : u ∈ dir Ω) : divergence Ω u ∈ meanZero Ω := by
  rw [meanZero_iff,← integral_one]
  have hp : constantOne Ω ∈ scalarFirst Ω false := ⟨_,constant_gradient Ω⟩
  have h := pressure_parts (trace_density Ω) hp hu
  rw [gradQ,(scalarGradient Ω false).eval (constant_gradient Ω),inner_zero_left] at h
  exact neg_eq_zero.mp h.symm

/-- The pressure norm is bounded by a uniform multiple of the gradient
norm of the trial obtained from its two projected derivatives. -/
theorem trial_stable (ht : Estimate Ω C) (hc : 0 ≤ C) (hm : q ∈ meanZero Ω)
    (hp : Row q 0 p) (hw : Row q 1 w) :
    ‖q‖ ≤ (2*C+2)*‖grad Ω (trial p w)‖ := by
  have hz := normalized_div (trial_dir hp.1 hw.1)
  rw [trial_div hp.1 hw.1] at hz
  have h := (ht _ _ (conjugate hp hw) ((meanZero Ω).sub_mem hm hz)).trans
    (mul_le_mul_of_nonneg_left (trial_rotation hp.1 hw.1) hc)
  rw [← trial_div hp.1 hw.1] at h
  have hb : ‖divergence Ω (trial p w)‖ ≤ 2*‖grad Ω (trial p w)‖ := trace_bound _
  linarith only [h,hb,norm_sub_norm_le q (divergence Ω (trial p w))]

end Conjugacy

end CNSAV.Domain
