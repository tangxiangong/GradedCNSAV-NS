import CNSAV.PressureQuadratic

/-! Pass the quadratic scalar interpolation estimate to arbitrary H² data without assuming a continuous pressure trace. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {x y z c : Plane} {φ : Plane → ℝ} {f : Plane → Plane}
    {s t a C : ℝ} {p q : Scalar Ω} {u v : Velocity Ω} {B : Radii Ω}
variable {n : ℕ} {h A κ : ℝ} {mesh : Triangulation Ω n h A}
    {T : Triangle} {i : Fin n} {ψ : Plane → ℝ}
    {X : Whole ℝ} {G : Whole (Plane →L[ℝ] ℝ)}
namespace AffinePressure
open InteriorZoom

/-- The smooth sequence converges in mass while preserving a
uniform local Hessian energy bound after summation. Select a member
within the remaining mass allowance before interpolating its values. -/
theorem order_two (mesh : Triangulation Ω n h A) (ha : 2 ≤ A)
    (hp : p ∈ second Ω) :
    ∃ q, AffineScalar mesh q ∧ ‖p-q‖ ≤ A*h^2*secondNorm p := by
  by_cases h₀ : p=0
  · subst p
    refine ⟨0,⟨(scalarFirst Ω false).zero_mem,fun _ =>
      ⟨_,(FEM.Polynomial.constant 0).mono (by decide),ae_restrict_of_ae rep_zero⟩⟩,?_⟩
    simp [secondNorm,firstNorm]
  have hh := mesh.pos
  have hp₀ := norm_pos_iff.mpr h₀
  obtain ⟨B⟩ := Ω.radii
  obtain ⟨k,hk⟩ := ((approx_limit B p).eventually
    (Metric.ball_mem_nhds p (show 0 < h^2*‖p‖ by positivity))).exists
  rw [dist_comm,dist_eq_norm] at hk
  obtain ⟨q,hq,he⟩ := quadratic mesh (regular B.center B.pos k _) (approx_ae B k p)
  have he' := he.trans (mul_le_mul_of_nonneg_left (second_smooth B hp k) (by positivity))
  have hq' : ‖approx B k p-q‖ ≤ 2*h^2*‖grad Ω (gradQ Ω p)‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    exact he'.trans (by nlinarith only [show 0 ≤ h^4*‖grad Ω (gradQ Ω p)‖^2 by positivity])
  refine ⟨q,hq,(norm_sub_le_norm_sub_add_norm_sub p (approx B k p) q).trans
    ((add_le_add hk.le hq').trans (le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ha (sq_nonneg h)) ((scalarSecond Ω).nonneg p))))⟩
  change _ ≤ 2*h^2*secondNorm p
  unfold secondNorm firstNorm
  nlinarith only [show 0 ≤ h^2*‖p‖ by positivity,show 0 ≤ h^2*‖gradQ Ω p‖ by positivity]

end AffinePressure

end CNSAV.Domain
