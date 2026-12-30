import CNSAV.RTBubble

/-! Exact inversion of the cell moments on the kernel of the edge degrees of freedom. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace Raviart
variable {x y z v w : Plane} {f g : Plane → Plane} {T : Triangle}
    {i j : Fin 3} {s t a b c M : ℝ} {φ ψ : Plane → ℝ}
    {n : ℕ} {h A κ : ℝ} {mesh : Triangulation Ω n h A}

/-- The inverse of the two-by-two matrix of integrated cell bubbles. -/
noncomputable def correct (v : Plane) : Plane :=
  !₂[-16*v 0-8*v 1,-8*v 0-16*v 1]

/-- The cell integral of the bubble with parameter `correct v` is `v`.
The coefficients are computed by the exact triangular monomial formula. -/
theorem correct_integral (v : Plane) :
    (∫ x in interior reference, bubble (correct v) x)=v := by
  let w := correct v
  have h₀ (x : Plane) : bubble w x 0=
      w 0*monomial 2 0 x+w 1*monomial 1 1 x-w 0*monomial 1 0 x := by
    rw [bubble_coord]; unfold monomial; ring
  have h₁ (x : Plane) : bubble w x 1=
      w 0*monomial 1 1 x+w 1*monomial 0 2 x-w 1*monomial 0 1 x := by
    rw [bubble_coord]; unfold monomial; ring
  have hi (a b : ℕ) (c : ℝ) := (on_reference (monomial_continuous a b)).const_mul c
  have hj (a b c d : ℕ) (u v : ℝ) : IntegrableOn
      (fun x => u*monomial a b x+v*monomial c d x) (interior reference) :=
    (hi _ _ _).add (hi _ _ _)
  ext i
  have hc := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
    (on_reference (bubble_smooth w).continuous)
  change (∫ x in interior reference, bubble w x i)=(∫ x in interior reference, bubble w x) i at hc
  rw [← hc]
  fin_cases i
  · change (∫ x in interior reference, bubble w x 0)=v 0
    simp_rw [h₀]
    rw [integral_sub (hj _ _ _ _ _ _) (hi _ _ _),
      integral_add (hi _ _ _) (hi _ _ _)]
    simp only [integral_const_mul,monomial_integral]
    norm_num [Nat.factorial,w,correct]
    ring
  · change (∫ x in interior reference, bubble w x 1)=v 1
    simp_rw [h₁]
    rw [integral_sub (hj _ _ _ _ _ _) (hi _ _ _),
      integral_add (hi _ _ _) (hi _ _ _)]
    simp only [integral_const_mul,monomial_integral]
    norm_num [Nat.factorial,w,correct]
    ring

end Raviart

end CNSAV.Domain
