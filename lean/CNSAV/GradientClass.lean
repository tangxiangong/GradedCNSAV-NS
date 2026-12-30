import CNSAV.FractionalDifference
import CNSAV.IntegerNorms

/-! Physical order 1+r defined through the full weak gradient. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ} {hs : strong Ω ≤ bounded Ω}

/-- For the unrestricted first-order space H with gradient D,
measure the field by its mass and the gradient by the order-r norm.
The construction applies both on the polygon and on the plane. -/
noncomputable def gradientClass {μ : Measure Plane} [SFinite μ]
    (H : Submodule ℝ (Lp Plane 2 μ)) (D : Lp Plane 2 μ →ₗ[ℝ] Lp Tensor 2 μ) (r : ℝ) :
    ClassNorm (Lp Plane 2 μ) where
  space := H ⊓ (fractionalClass Tensor μ r).space.comap D
  size v := ‖v‖+(fractionalClass Tensor μ r).size (D v)
  nonneg _ := add_nonneg (norm_nonneg _) ((fractionalClass Tensor μ r).nonneg _)
  add x hx y hy := by
    rw [map_add,add_add_add_comm ‖x‖]
    exact add_le_add (norm_add_le _ _) ((fractionalClass Tensor μ r).add _ hx.2 _ hy.2)
  neg v hv := by rw [map_neg,norm_neg,(fractionalClass Tensor μ r).neg _ hv.2]
  zero := by rw [map_zero,norm_zero,(fractionalClass Tensor μ r).zero,add_zero]

/-- Concrete ordinary Sobolev spaces on the physical domain.
There are no boundary or divergence conditions. -/
noncomputable def sobolev (Ω : Polygon) (r : ℝ) : Sobolev (Velocity Ω) :=
  classes (fractionalClass Plane (area Ω) r) (gradientClass (first Ω) (grad Ω) r)

/-- Order 1+r controls mass and the full first-order norm with constant one. -/
theorem high_first (r : ℝ) (v : Velocity Ω) : firstNorm v ≤ (sobolev Ω r).high.size v :=
  add_le_add (le_refl _) (le_add_of_nonneg_right (norm_nonneg _))

/-- The ordinary high norm bounds the L² norm. -/
theorem high_mass (r : ℝ) (v : Velocity Ω) : ‖v‖ ≤ (sobolev Ω r).high.size v :=
  (le_add_of_nonneg_right (norm_nonneg _)).trans (high_first r v)

end CNSAV.Domain
