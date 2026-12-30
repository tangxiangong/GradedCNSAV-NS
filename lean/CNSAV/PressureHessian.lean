import CNSAV.PressureDifferential
import CNSAV.VertexRemainder

/-! Control the classical Hessian of a smooth pressure approximation by the original unrestricted weak Hessian. -/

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

/-- The weak derivative of the covector field has mass controlled
by the four entries of the pressure Hessian. The second derivative
is tested in the interior only. -/
theorem second_weak (hp : p ∈ second Ω) :
    ∃ H : Whole (Plane →L[ℝ] Plane →L[ℝ] ℝ),
      WeakDerivative Ω.region (slope p) H ∧ ‖H‖^2 ≤ ‖grad Ω (gradQ Ω p)‖^2 := by
  let u := gradQ Ω p
  let U := grad Ω u
  let Q (x) := action.flip (rep U x)
  have hd : WeakDerivative Ω.region (rep u) Q := gradient_weak hp.2
  have hi : Integrable Q := action.flip.integrable_comp (rep_integrable U)
  let L := (ContinuousLinearMap.compL ℝ Plane Plane (Plane →L[ℝ] ℝ) covector).comp action.flip
  have hl : ∀ z, ‖L z‖ ≤ ‖z‖ := by
    intro z
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    change ‖covector (multiply x z)‖ ≤ _
    rw [covector_norm,mul_comm]
    exact multiply_bound x z
  have hm : MemLp (rep U) 2 (area Ω) := (rep_mem U).restrict _
  obtain ⟨H,he,hb⟩ := Taylor.lifted_map (F := Plane →L[ℝ] Plane →L[ℝ] ℝ) hm L hl
  exact ⟨H,(Taylor.postcompose hd (rep_integrable u) hi covector).congr
    (ae_restrict_of_ae (slope_ae p).symm) he.symm,
    hb.trans_eq (mass_square_ae (rep_ae U).symm).symm⟩

/-- Uniform Hessian control along a mass-convergent smooth sequence. -/
theorem second_smooth (B : Radii Ω) (hp : p ∈ second Ω) (n : ℕ) :
    (∫ x, ‖fderiv ℝ (fderiv ℝ (InteriorZoom.smooth B.center B.a n
      (spread Ω ℝ p))) x‖^2 ∂area Ω) ≤ ‖grad Ω (gradQ Ω p)‖^2 := by
  obtain ⟨H,hH,hb⟩ := second_weak hp
  exact (InteriorZoom.hessian_mass B (slope_weak hp.1) hH n).trans hb

end AffinePressure

end CNSAV.Domain
