import CNSAV.DiskNodal
import CNSAV.PolynomialGradient

/-! Simultaneous mass approximation and gradient stability for no-slip test functions on the original family of triangulations. -/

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

/-- Elementwise estimates hold simultaneously almost everywhere on the
original domain, with the actual weak gradient of the interpolant. -/
theorem almost (hv : v ∈ dir Ω)
    (he : ∀ i, rep v =ᵐ[volume.restrict (interior (mesh.elem i).cell)]
      (mesh.elem i).interpolate (nodal u h)) :
    ∀ᵐ x ∂area Ω, ‖(v-u) x‖^2 ≤ cost u h x ∧
      ‖grad Ω v x‖^2 ≤ (64*(A/h)^2)*cost u h x := by
  apply cells_ae mesh
  intro i
  have hd := gradient_cell (mesh := mesh) (l := i) (dir_first Ω hv)
    (((mesh.elem i).interpolate_field (nodal u h)).smooth) (he i)
  filter_upwards [ae_restrict_mem isOpen_interior.measurableSet,he i,
    ae_restrict_of_ae (rep_sub v u),cell_rep mesh (v-u) i,cell_rep mesh (grad Ω v) i,hd]
      with x hx hi hu hh hg hj
  rw [← hh,hu,Pi.sub_apply,hi,← hg,hj]
  exact cell_estimate (mesh.shape i) (mesh.diameter i) (interior_subset hx) u

/-- The common majorant costs at most six mesh diameters in mass. -/
theorem approximation_mass (hu : u ∈ dir Ω) (hh : 0 < h)
    (he : ∀ᵐ x ∂area Ω, ‖(v-u) x‖^2 ≤ cost u h x) :
    ‖u-v‖ ≤ 6*h*‖grad Ω u‖ := by
  obtain ⟨hi,hb⟩ := total_cost hu hh
  rw [norm_sub_rev]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mass_square]
  apply ((integral_mono_ae (mass_integrable (Lp.memLp (v-u))) hi he).trans hb).trans
  nlinarith only [mul_nonneg (sq_nonneg h) (sq_nonneg ‖grad Ω u‖)]

/-- The inverse mesh factor in the gradient estimate cancels the diameter
exactly before taking norms. -/
theorem approximation_gradient (hu : u ∈ dir Ω) (hh : 0 < h) (ha : 1 ≤ A)
    (he : ∀ᵐ x ∂area Ω, ‖grad Ω v x‖^2 ≤ (64*(A/h)^2)*cost u h x) :
    ‖grad Ω v‖ ≤ 48*A*‖grad Ω u‖ := by
  obtain ⟨hi,hb⟩ := total_cost hu hh
  have hm := integral_mono_ae (mass_integrable (Lp.memLp (grad Ω v))) (hi.const_mul _) he
  rw [integral_const_mul] at hm
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mass_square]
  apply (hm.trans (mul_le_mul_of_nonneg_left hb (by positivity))).trans
  rw [show 64*(A/h)^2*(32*h^2*‖grad Ω u‖^2)=2048*(A*‖grad Ω u‖)^2 by field_simp; ring]
  nlinarith only [sq_nonneg (A*‖grad Ω u‖)]

/-- A no-slip approximation common to MINI and Taylor–Hood. Both constants
are uniform in h and neither estimate assumes second derivatives. -/
theorem approximate (mesh : Triangulation Ω n h A) (hu : u ∈ dir Ω) :
    ∃ v ∈ dir Ω, PiecePoly mesh 1 (rep v) ∧ ‖u-v‖ ≤ 6*h*‖grad Ω u‖ ∧
      ‖grad Ω v‖ ≤ 48*A*‖grad Ω u‖ := by
  obtain ⟨v,hv,hp,he⟩ := averaged_velocity mesh u
  obtain ⟨i,_⟩ := mesh.largest
  have hm := almost hv he
  exact ⟨v,hv,hp,approximation_mass hu mesh.pos (hm.mono fun _ h => h.1),
    approximation_gradient hu mesh.pos (mesh.shape i).one (hm.mono fun _ h => h.2)⟩

end Mixed

end CNSAV.Domain
