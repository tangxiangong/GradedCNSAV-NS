import CNSAV.PairedSum

/-! Global pressure-gradient test for Taylor–Hood on all uniform experimental meshes with at least two subdivisions. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
variable {i j k m n : ℕ} {x y z : Plane} {r s t a b c : ℝ} {φ ψ : Plane → ℝ}
    {T : Triangle} {Ω : Polygon}
namespace Tile
variable {u v : Tile m} {l : Fin 3}
open Domain.Mixed FEM.Fan
variable {g : Tile m → Plane} {Y : Plane → ℝ} {q : Scalar box} {w : Velocity box}

/-- The velocity mass bound loses only the fixed factor three. -/
theorem Representation.mass (h : Representation q w Y g) (hm : 0 < m) :
    ‖w‖ ≤ 3*(size m)^2*‖gradQ box q‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,h.mass_total hm,h.gradient_total hm,← total_mul]
  refine total_le (fun u => (paired_cont Y g u).norm.pow 2) (fun _ => continuous_const) ?_
  intro u y hy
  rw [← mul_add]
  exact h.paired_mass u hy

/-- Lower bound after summation over the whole triangulation,
including both boundary corners. -/
theorem Representation.energy (h : Representation q w Y g) (hm : 2 ≤ m) :
    meanBubble*(size m*‖gradQ box q‖)^2 ≤
      3*(4*shapeBound)^2*⟪gradQ box q,w⟫ := by
  have hp : 0 < m := by omega
  rw [mul_pow,h.gradient_total hp,← total_mul,← total_profile,h.work_total hp,← total_mul]
  refine total_le (fun u => (show Continuous profile by unfold profile; fun_prop).mul
    continuous_const) (fun u => continuous_const.mul
    (continuous_const.inner (𝕜 := ℝ) (paired_cont Y g u))) ?_
  intro u y hy
  simp only [← mul_add]
  rw [← mul_assoc]
  exact h.paired_energy hm u hy

/-- Inverse estimate with the same reference polynomial constant and
the fixed mass factor. -/
theorem Representation.gradient_bound (h : Representation q w Y g) (hm : 0 < m)
    (hw : w ∈ dir box) (hs : VelocityShape (mesh hm) .taylorHood (rep w))
    (ref : PolynomialConstant c) :
    ‖grad box w‖ ≤ 2*shapeBound*(3*c)*(size m*‖gradQ box q‖) := by
  have ha := zero_lt_one.trans_le shape_one
  have hc := ref.vector.one
  have h₁ : shapeBound ≤ 2*shapeBound*c := by nlinarith
  have geom := (mesh hm).geometry h₁ ref le_rfl
  have hi := gradient_inverse geom (dir_first box hw) (hs.cubic.mono (by decide))
  apply le_of_mul_le_mul_left _ (mesh hm).pos
  exact (hi.trans (mul_le_mul_of_nonneg_left (h.mass hm) (by positivity))).trans_eq (by ring)

end Tile

end CNSAV.Experiment
