import CNSAV.PairedCost

/-! Exact quadratic form of the diagonal correction and contribution of the interior vertex. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
variable {i j k m n : ℕ} {x y z : Plane} {r s t a b c : ℝ} {φ ψ : Plane → ℝ}
    {T : Triangle} {Ω : Polygon}
namespace Tile
variable {u v : Tile m} {l : Fin 3}
open Domain.Mixed FEM.Fan
variable {g : Tile m → Plane} {Y : Plane → ℝ} {q : Scalar box} {w : Velocity box}

/-- Work of the tangential edge field at one reference point. -/
noncomputable def tangential (Y : Plane → ℝ) (g : Tile m → Plane) (u : Tile m) (y : Plane) :=
  ⟪g u,edgeTest box u.triangle Y (u.triangle.map y)⟫

/-- The diagonal term detects the sum of the two gradients including
its normal component. Both maps are evaluated at the same reference point. -/
theorem work_identity (Y : Plane → ℝ) (g : Tile m → Plane) (u : Tile m) (y : Plane) :
    ⟪g u,paired Y g u (u.triangle.map y)⟫+
      ⟪g u.partner,paired Y g u.partner (u.partner.triangle.map y)⟫ =
    tangential Y g u y+tangential Y g u.partner y+
      y 0*y 1*((size m)^2*‖g u+g u.partner‖^2) := by
  simp only [paired,tangential,diagonal,weight_map,involution u,
    inner_add_right,real_inner_smul_right,add_comm (g u.partner) (g u)]
  rw [← real_inner_self_eq_norm_sq (g u+g u.partner),inner_add_left]
  simp only [inner_add_right]
  ring

/-- The edge contribution is nonnegative even on an omitted corner. -/
theorem Representation.nonnegative (h : Representation q w Y g)
    (u : Tile m) (hy : y ∈ reference) : 0 ≤ tangential Y g u y := by
  rw [tangential,edgeTest,inner_sum]
  exact Finset.sum_nonneg fun l _ => row_nonneg box (h.slope u) ⟨_,hy,rfl⟩ l

/-- On the half with an interior vertex the original tangential test
already bounds the local pressure gradient. -/
theorem Representation.vertex_work (h : Representation q w Y g)
    (hu : InteriorVertex box u.triangle) (hy : y ∈ reference) :
    profile y*((size m)^2*‖g u‖^2) ≤ (4*shapeBound)^2*tangential Y g u y := by
  rw [← profile_pull u.triangle]
  exact edge_coercive (h.slope u) (regular u) hu ⟨_,hy,rfl⟩

end Tile

end CNSAV.Experiment
