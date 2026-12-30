import CNSAV.EdgeMass
import CNSAV.EdgeLower
import CNSAV.BubbleDominance

/-! A coercive local pairing for Taylor–Hood, requiring only one interior vertex per triangle. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {x y z c : Plane} {φ : Plane → ℝ} {f : Plane → Plane}
    {s t a C : ℝ} {p q : Scalar Ω} {u v : Velocity Ω} {B : Radii Ω}
variable {n : ℕ} {h A κ : ℝ} {mesh : Triangulation Ω n h A}
    {T U : Triangle} {i j : Fin n} {ψ : Plane → ℝ} {r d M : ℝ}
    {b g w : Plane} {e : Element} {k : Plane → ℝ}
namespace Mixed
open Fan
variable {l m r₁ : Fin 3} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Plane → ℝ} {p₀ : Plane}
open scoped Classical

/-- The tangential data pair with the gradient as perfect squares. -/
theorem row_pair (hp : Along T F g) (hl : node T l ∈ Ω.region) (x : Plane) :
    ⟪g,row Ω T F (node T l) x⟫=
      ∑ m, (bary T l x*bary T m x)*⟪g,node T m-node T l⟫^2 := by
  rw [row,if_pos hl,hat_local,expansion,real_inner_smul_right,inner_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [real_inner_smul_right,tangent,real_inner_smul_right,hp _ (node_mem _ _) _ (node_mem _ _)]
  ring

/-- Each interior or omitted row contributes nonnegatively. -/
theorem row_nonneg (Ω : Polygon) (hp : Along T F g) (hx : x ∈ T.cell) (l : Fin 3) :
    0 ≤ ⟪g,row Ω T F (node T l) x⟫ := by
  by_cases hl : node T l ∈ Ω.region
  · rw [row_pair hp hl]
    exact Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (interval hx l).1 (interval hx j).1) (sq_nonneg _)
  simp [row,hl]

/-- At a retained vertex every incident pressure increment is controlled
by the pairing, with the same cubic bubble as in the MINI element. -/
theorem controls (hp : Along T F g) (hx : x ∈ T.cell)
    (hl : node T l ∈ Ω.region) (m : Fin 3) :
    T.bubble x*⟪g,node T m-node T l⟫^2 ≤ ⟪g,edgeTest Ω T F x⟫ := by
  rw [edgeTest,inner_sum]
  refine le_trans ?_ (Finset.single_le_sum (f := fun k => ⟪g,row Ω T F (node T k) x⟫)
    (fun k _ => row_nonneg Ω hp hx k) (Finset.mem_univ l))
  dsimp only
  rw [row_pair hp hl]
  have hn (j) := mul_nonneg (mul_nonneg (interval hx l).1 (interval hx j).1)
    (sq_nonneg ⟪g,node T j-node T l⟫)
  refine le_trans ?_ (Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ m))
  by_cases h : l=m
  · simp [h]
  exact mul_le_mul_of_nonneg_right (edge_dominates hx h) (sq_nonneg _)

/-- Pointwise lower bound, uniform in the diameter and in the
choice of the interior vertex of this cell. -/
theorem edge_coercive (hp : Along T F g) (hs : T.Shape h A) (hi : InteriorVertex Ω T)
    (hx : x ∈ T.cell) :
    T.bubble x*(h^2*‖g‖^2) ≤ (4*A)^2*⟪g,edgeTest Ω T F x⟫ := by
  obtain ⟨z,hz,hl⟩ := hi
  rw [← node_range] at hz
  obtain ⟨l,rfl⟩ := hz
  obtain ⟨m,hm⟩ := large_increment hs l g
  apply (mul_le_mul_of_nonneg_left hm (bubble_interval hx).1).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (controls hp hx hl m) (sq_nonneg _)

end Mixed

end CNSAV.Domain
