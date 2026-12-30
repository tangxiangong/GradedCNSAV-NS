import CNSAV.PairedWork

/-! Uniform coercivity on each two-triangle parallelogram including the boundary and corners. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
variable {i j k m n : ℕ} {x y z : Plane} {r s t a b c : ℝ} {φ ψ : Plane → ℝ}
    {T : Triangle} {Ω : Polygon}
namespace Tile
variable {u v : Tile m} {l : Fin 3}
open Domain.Mixed FEM.Fan
variable {g : Tile m → Plane} {Y : Plane → ℝ} {q : Scalar box} {w : Velocity box}

private theorem both_norms (x y : Plane) :
    ‖x‖^2+‖y‖^2 ≤ 3*(‖x‖^2+‖x+y‖^2) := by
  have h := norm_sub_le (x+y) x
  rw [add_sub_cancel_left] at h
  have hp := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith only [hp,sq_nonneg (‖x+y‖-‖x‖),sq_nonneg ‖x+y‖]

private theorem combine (x y : Plane) (hp : 0 ≤ a) (hd : 1 ≤ b) (he : 0 ≤ c)
    (hx : a*‖x‖^2 ≤ b*r) (hy : a*‖x+y‖^2 ≤ t) :
    a*(‖x‖^2+‖y‖^2) ≤ 3*b*(r+c+t) := by
  have ht := (mul_nonneg hp (sq_nonneg _)).trans hy
  linarith only [mul_le_mul_of_nonneg_left (both_norms x y) hp,hx,hy,
    le_mul_of_one_le_left ht hd,mul_nonneg (zero_le_one.trans hd) he]

/-- Coercivity on the pair costs a fixed factor of three compared
with the interior-vertex test. No cell is discarded. -/
theorem Representation.paired_energy (h : Representation q w Y g)
    (hm : 2 ≤ m) (u : Tile m) (hy : y ∈ reference) :
    profile y*((size m)^2)*(‖g u‖^2+‖g u.partner‖^2) ≤
      3*(4*shapeBound)^2*(⟪g u,paired Y g u (u.triangle.map y)⟫+
        ⟪g u.partner,paired Y g u.partner (u.partner.triangle.map y)⟫) := by
  rw [work_identity]
  obtain ⟨hp,hk,_⟩ := product_bounds hy
  have ha := mul_nonneg hp (sq_nonneg (size m))
  have hd : 1 ≤ (4*shapeBound)^2 := by nlinarith [shape_one]
  have ht : profile y*(size m)^2*‖g u+g u.partner‖^2 ≤
      y 0*y 1*((size m)^2*‖g u+g u.partner‖^2) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hk (by positivity)
  rcases pair_vertex hm u with hu|hv
  · have he := h.vertex_work hu hy
    rw [← mul_assoc] at he
    exact combine _ _ ha hd (h.nonnegative u.partner hy) he ht
  · have he := h.vertex_work hv hy
    rw [← mul_assoc] at he
    rw [add_comm (g u) (g u.partner)] at ht
    rw [add_comm (‖g u‖^2),add_comm (tangential Y g u y),add_comm (g u) (g u.partner)]
    exact combine _ _ ha hd (h.nonnegative u hy) he ht

end Tile

end CNSAV.Experiment
