import CNSAV.PairedField

/-! A mesh-independent mass cost for the paired pressure test. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
variable {i j k m n : ℕ} {x y z : Plane} {r s t a b c : ℝ} {φ ψ : Plane → ℝ}
    {T : Triangle} {Ω : Polygon}
namespace Tile
variable {u v : Tile m} {l : Fin 3}
open Domain.Mixed FEM.Fan
variable {g : Tile m → Plane} {Y : Plane → ℝ} {q : Scalar box} {w : Velocity box}

/-- The first two barycentric factors are in the unit interval on
the closed reference cell. Their product dominates the MINI profile. -/
theorem product_bounds (hy : y ∈ reference) :
    0 ≤ profile y ∧ profile y ≤ y 0*y 1 ∧ y 0*y 1 ≤ 1 := by
  obtain ⟨ha,hb,hc⟩ := (reference_iff _).mp hy
  exact ⟨mul_nonneg (mul_nonneg ha hb) (by linarith),
    mul_le_of_le_one_right (mul_nonneg ha hb) (by linarith),
    mul_le_one₀ (by linarith) hb (by linarith)⟩

/-- The additional quadratic part costs at most the two neighboring
gradient norms times the square of the physical diameter. -/
theorem paired_norm (hp : Along u.triangle Y (g u)) (hy : y ∈ reference) :
    ‖paired Y g u (u.triangle.map y)‖ ≤
      (size m)^2*(2*‖g u‖+‖g u.partner‖) := by
  have he := edge_le box hp u.diameter.le (show u.triangle.map y ∈ u.triangle.cell from ⟨_,hy,rfl⟩)
  obtain ⟨hn,hp,hl⟩ := product_bounds hy
  have hd : ‖diagonal g u (u.triangle.map y)‖ ≤ (size m)^2*(‖g u‖+‖g u.partner‖) := by
    rw [diagonal,weight_map,norm_smul,Real.norm_of_nonneg (hn.trans hp),
      norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
    apply (mul_le_of_le_one_left (by positivity) hl).trans
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (sq_nonneg _)
  exact ((norm_add_le _ _).trans (add_le_add he hd)).trans_eq (by ring)

/-- Summing the two squares costs a factor of nine, independent of
the grid spacing and of the element indices. -/
theorem Representation.paired_mass (h : Representation q w Y g) (u : Tile m)
    (hy : y ∈ reference) :
    ‖paired Y g u (u.triangle.map y)‖^2+
      ‖paired Y g u.partner (u.partner.triangle.map y)‖^2 ≤
      (3*(size m)^2)^2*(‖g u‖^2+‖g u.partner‖^2) := by
  have he := paired_norm (h.slope u) hy
  have hf := paired_norm (h.slope u.partner) hy
  rw [involution u] at hf
  apply (add_le_add (pow_le_pow_left₀ (norm_nonneg _) he 2)
    (pow_le_pow_left₀ (norm_nonneg _) hf 2)).trans
  linarith only [sq_nonneg ((size m)^2*(‖g u‖-‖g u.partner‖))]

end Tile

end CNSAV.Experiment
