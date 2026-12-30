import CNSAV.PolynomialHessian
import CNSAV.HessianColumn

/-! Identification and physical estimates of the broken Hessian for lift errors. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {n k : ℕ} {h A κ C : ℝ} {mesh : Triangulation Ω n h A}

/-- On a global H² velocity, the elementwise derivative of the
gradient is the recombination of the two ordinary column derivatives. -/
theorem strong_cells (mesh : Triangulation Ω n h A) (hu : u ∈ strong Ω) :
    CellDerivative mesh (grad Ω u)
      ((liftColumn 0).compLp (grad Ω (derivative Ω 0 u))+
        (liftColumn 1).compLp (grad Ω (derivative Ω 1 u))) := by
  have h := (cell_graph mesh Tensor).combine _ _ _ _
    (column_cell mesh (strong_derivative hu 0) 0) (column_cell mesh (strong_derivative hu 1) 1) 1
  rw [one_smul,one_smul] at h
  unfold derivative at h ⊢
  simp only [LinearMap.comp_apply,columns_sum] at h ⊢
  exact h

/-- The physical strong norm controls the broken norm on every
triangulation, with no factor depending on cell size. -/
theorem strong_hessian (mesh : Triangulation Ω n h A) (hu : u ∈ strong Ω) :
    brokenHessian mesh u ≤ strongNorm u := by
  rw [brokenHessian,(strong_cells mesh hu).value,strongNorm]
  apply (norm_add_le _ _).trans
  exact add_le_add ((liftColumn_mass 0 _).trans
    (le_add_of_nonneg_left (show 0 ≤ firstNorm u from add_nonneg (norm_nonneg _) (norm_nonneg _)))) (liftColumn_mass 1 _)

/-- On the difference of a strong and a piecewise polynomial
field, both derivatives are genuine weak derivatives on each cell. -/
theorem difference_pieces (geom : Geometry mesh κ C) (hu : u ∈ strong Ω)
    (hv : v ∈ first Ω) (hp : PiecePoly mesh 3 (rep v)) :
    ∃ b : Pieces mesh Tensor, FEM.assemble b.value =ᵐ[volume] rep (grad Ω (u-v)) ∧
      b.mass ≤ ‖grad Ω (u-v)‖^2 ∧ b.energy ≤ brokenHessian mesh (u-v)^2 := by
  have h₁ : CellDerivative mesh (grad Ω u) (differential mesh (grad Ω u)) := by
    rw [(strong_cells mesh hu).value]
    exact strong_cells mesh hu
  have h := (cell_graph mesh Tensor).combine _ _ _ _ h₁ (polynomial_hessian geom hv hp).1 (-1)
  rw [neg_one_smul,neg_one_smul,← sub_eq_add_neg,← sub_eq_add_neg,← map_sub,
    ← map_sub,← map_sub] at h
  obtain ⟨b,he,hm,hd⟩ := h.pieces
  exact ⟨b,he,hm.le,hd.le⟩

end CNSAV.Domain
