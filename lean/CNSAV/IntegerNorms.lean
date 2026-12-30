import CNSAV.WeakParts
import CNSAV.SobolevCouples

/-! Integer Sobolev norms on the physical polygon. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}

/-- Full order-one class of vector fields. -/
noncomputable def firstClass (Ω : Polygon) : ClassNorm (Velocity Ω) where
  space := first Ω
  size := firstNorm
  nonneg z := add_nonneg (norm_nonneg _) (norm_nonneg _)
  add z _ w _ := by
    unfold firstNorm
    rw [map_add]
    linarith only [norm_add_le z w,norm_add_le (grad Ω z) (grad Ω w)]
  neg _ _ := by simp [firstNorm]
  zero := by simp [firstNorm]

/-- Scalar H² norm, with all order-two derivatives in the
gradient of the interior gradient. -/
noncomputable def secondNorm (q : Scalar Ω) := ‖q‖+firstNorm (gradQ Ω q)

/-- Full order-two scalar class. -/
noncomputable def scalarSecond (Ω : Polygon) : ClassNorm (Scalar Ω) where
  space := second Ω
  size := secondNorm
  nonneg z := add_nonneg (norm_nonneg _) ((firstClass Ω).nonneg _)
  add z hz w hw := by
    unfold secondNorm
    rw [map_add]
    have h : firstNorm (gradQ Ω z+gradQ Ω w) ≤ firstNorm (gradQ Ω z)+firstNorm (gradQ Ω w) :=
      (firstClass Ω).add _ hz.2 _ hw.2
    linarith only [norm_add_le z w,h]
  neg _ _ := by simp [secondNorm,firstNorm]
  zero := by simp [secondNorm,firstNorm]

/-- Combine the order-one space and a specified pair of fractional
classes into the domain Sobolev triple. -/
noncomputable def classes (L U : ClassNorm (Velocity Ω)) : Sobolev (Velocity Ω) :=
  ⟨firstClass Ω,L,U⟩

end CNSAV.Domain
