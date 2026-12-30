import CNSAV.BallToShape
import CNSAV.InballUpper
import CNSAV.FiniteShapes

/-! Conversion in both directions between geometric quasi-uniformity and uniform affine shape estimates on conforming meshes. -/

namespace CNSAV.FEM
open Set Metric MeasureTheory Filter Domain
open scoped Topology RealInnerProductSpace
variable {Ω : Polygon} {T : Triangle} {n : ℕ} {h A κ r s : ℝ} {x y z : Plane}

/-- Every triangulation in the affine convention is geometrically
shape regular and quasi-uniform. The conversion factor is uniform. -/
theorem Triangulation.regular (m : Triangulation Ω n h A) (i : Fin n) :
    (m.elem i).Regular h (8*A) := by
  have p := m.shape i
  have hA := zero_lt_one.trans_le p.one
  have hp := p.pos
  have hd := (div_le_iff₀ hA).mp p.diameter_lower
  refine ⟨by linarith only [hd,hp],h/(8*A),by positivity,p.inball,(m.diameter i).trans_eq ?_⟩
  rw [mul_div_cancel₀ _ (by positivity)]

/-- Construct the triangulation required by the finite element proofs
from a conforming partition, its actual maximum diameter and the two
physical regularity inequalities. The original ordering is retained. -/
theorem Triangulation.of_regular (hk : 1 ≤ κ) (elem : Fin n → Triangle)
    (cover : (⋃ i, (elem i).cell)=closure Ω.region)
    (disjoint : Pairwise (fun i j => Disjoint (interior (elem i).cell)
      (interior (elem j).cell)))
    (conforming : ∀ i j, i ≠ j → (elem i).cell ∩ (elem j).cell=
      convexHull ℝ ((elem i).map '' vertices ∩ (elem j).map '' vertices))
    (diameter : ∀ i, diam (elem i).cell ≤ h)
    (largest : ∃ i, diam (elem i).cell=h)
    (regular : ∀ i, (elem i).Regular h κ) :
    ∃ m : Triangulation Ω n h (affineBound κ), m.elem=elem := by
  obtain ⟨i,hi⟩ := largest
  have hp := (Fan.positive (elem i)).trans_eq hi
  exact ⟨⟨elem,cover,disjoint,conforming,diameter,⟨i,hi⟩,
    fun j => (regular j).shape hk hp (diameter j)⟩,rfl⟩

end CNSAV.FEM
