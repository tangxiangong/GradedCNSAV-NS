import CNSAV.EdgeTest

/-! Uniform pointwise control of the tangential Taylor–Hood test by the physical pressure gradient. -/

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

/-- The increment identity of the continuous affine pressure on the element. -/
def Along (T : Triangle) (F : Plane → ℝ) (g : Plane) :=
  ∀ x ∈ T.cell, ∀ y ∈ T.cell, F x-F y=⟪g,x-y⟫

/-- The norm of the tangential data is at most the squared diameter times
the local gradient norm. -/
theorem tangent_le (hp : Along T F g) (hd : diam T.cell ≤ h) (l m : Fin 3) :
    ‖tangent F (node T l) (node T m)‖ ≤ h^2*‖g‖ := by
  have hh := (dist_le_diam_of_mem T.compact.isBounded (node_mem T m) (node_mem T l)).trans hd
  rw [dist_eq_norm] at hh
  rw [tangent,norm_smul,hp _ (node_mem T m) _ (node_mem T l)]
  refine (mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)).trans ?_
  rw [mul_assoc,← sq,mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hh _) (norm_nonneg _)

/-- Convexity of the affine interpolant in barycentric coordinates. -/
theorem interpolated_le (hx : x ∈ T.cell) {f : Plane → Plane} (h : ∀ i, ‖f (node T i)‖ ≤ M) :
    ‖T.interpolate f x‖ ≤ M := by
  rw [expansion]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i, bary T i x*M := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul,Real.norm_of_nonneg (interval hx i).1]
      exact mul_le_mul_of_nonneg_left (h i) (interval hx i).1
    _ = M := by rw [← Finset.sum_mul,partition,one_mul]

/-- The three row estimates sum with total weight one. -/
theorem edge_le (Ω : Polygon) (hp : Along T F g) (hd : diam T.cell ≤ h) (hx : x ∈ T.cell) :
    ‖edgeTest Ω T F x‖ ≤ h^2*‖g‖ := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i, bary T i x*(h^2*‖g‖) := by
      apply Finset.sum_le_sum
      intro i _
      have hi := (interval hx i).1
      rw [row]
      split
      · rw [hat_local,norm_smul,Real.norm_of_nonneg hi]
        exact mul_le_mul_of_nonneg_left (interpolated_le hx (tangent_le hp hd i)) hi
      · rw [norm_zero]
        positivity
    _ = _ := by rw [← Finset.sum_mul,partition,one_mul]

end Mixed

end CNSAV.Domain
