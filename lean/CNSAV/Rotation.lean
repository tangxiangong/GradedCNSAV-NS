import CNSAV.Components

/-! Physical quarter turn, weak curl and divergence. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}

/-- Positive quarter turn in the mass space. -/
noncomputable def rotation (Ω : Polygon) : Velocity Ω →ₗ[ℝ] Velocity Ω :=
  (insertField Ω (1 : Fin 2)).comp (coord Ω 0)-
    (insertField Ω (0 : Fin 2)).comp (coord Ω 1)

/-- First component of the quarter turn. -/
theorem rotation_zero (u : Velocity Ω) :
    coord Ω (0 : Fin 2) (rotation Ω u)= -coord Ω 1 u := by
  simp [rotation,coord_insert]

/-- Second component of the quarter turn. -/
theorem rotation_one (u : Velocity Ω) :
    coord Ω (1 : Fin 2) (rotation Ω u)=coord Ω 0 u := by
  simp [rotation,coord_insert]

/-- Invariance of the mass norm under a quarter turn. -/
theorem rotation_mass (u : Velocity Ω) : ‖rotation Ω u‖=‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,component_pair,component_pair,
    Fin.sum_univ_two,Fin.sum_univ_two,rotation_zero,rotation_one,inner_neg_left,inner_neg_right,
    neg_neg,add_comm]

/-- The weak derivative of a negative scalar. -/
theorem Diff.neg {p : Scalar Ω} (h : Diff b j p q) : Diff b j (-p) (-q) := by
  simpa using (Diff.combine (scalarGraph Ω b j).zero h (-1))

/-- Rotating both rows with the same orientation as the velocity. -/
noncomputable def rowRotation (g : MatrixField Ω) : MatrixField Ω :=
  assemble (fun p : Fin 2 × Fin 2 =>
    if p.1=0 then -coord Ω (1,p.2) g else coord Ω (0,p.2) g)

/-- Weak differentiation commutes with the quarter turn. -/
theorem Grad.turn (h : Grad b u g) : Grad b (rotation Ω u) (rowRotation g) := by
  intro i j
  fin_cases i
  · simp only [Fin.zero_eta,rotation_zero,rowRotation,coord_assemble,if_true]
    exact (h 1 j).neg
  · simp [rotation_one,rowRotation,coord_assemble]
    exact h 0 j

/-- The full gradient after rotation. -/
theorem rotation_gradient (hu : u ∈ first Ω) :
    grad Ω (rotation Ω u)=rowRotation (grad Ω u) :=
  (vectorGradient Ω false).eval (grad_spec hu).turn

/-- Frobenius norm invariance for tensor fields. -/
theorem rowRotation_mass (g : MatrixField Ω) : ‖rowRotation g‖=‖g‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,component_pair,component_pair,
    Fintype.sum_prod_type,Fintype.sum_prod_type]
  conv_lhs => rw [Fin.sum_univ_two]
  conv_rhs => rw [Fin.sum_univ_two]
  simp only [rowRotation,coord_assemble,if_true,if_neg (show (1 : Fin 2) ≠ 0 by decide),
    inner_neg_left,inner_neg_right,neg_neg]
  rw [add_comm]

/-- Scalar curl, with positive sign on the first directional
derivative of the second component. -/
noncomputable def curl (Ω : Polygon) : Velocity Ω →ₗ[ℝ] Scalar Ω :=
  (coord Ω ((1,0) : Fin 2 × Fin 2)-coord Ω (0,1)).comp (grad Ω)

/-- The curl of a rotated H¹ vector is the original divergence. -/
theorem curl_rotation (hu : u ∈ first Ω) :
    curl Ω (rotation Ω u)=divergence Ω u := by
  simp [curl,rotation_gradient hu,rowRotation,coord_assemble,divergence,trace]

end CNSAV.Domain
