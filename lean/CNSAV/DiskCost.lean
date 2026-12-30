import CNSAV.DiskReflection
import CNSAV.DiskShift

/-! Comparison of all vertices of a closed cell to a single integrable majorant, with an explicit global coefficient. -/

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

/-- One local oscillation measure for every incident triangle. -/
noncomputable def cost (u : Velocity Ω) (h : ℝ) (x : Plane) :=
  (2/volume.real (ball (0:Plane) h))*variation u (2*h) x (rep u x)

/-- The majorant is nonnegative, including outside the polygon. -/
theorem cost_nonneg (u : Velocity Ω) (h : ℝ) (x : Plane) : 0 ≤ cost u h x :=
  mul_nonneg (div_nonneg zero_le_two measureReal_nonneg) (integral_nonneg fun _ => sq_nonneg _)

/-- All nodal errors at distance at most h are controlled by the
same cost function, independently of whether the vertex is interior. -/
theorem nodal_error (u : Velocity Ω) (hh : 0 < h) (hd : dist y x ≤ h) :
    ‖nodal u h y-rep u x‖ ≤ Real.sqrt (cost u h x) := by
  rw [norm_sub_rev]
  apply Real.le_sqrt_of_sq_le
  rw [cost,div_mul_eq_mul_div,le_div_iff₀' (disk_pos hh _),
    ← Measure.addHaar_real_ball_center volume y h]
  exact common_disk u hh hd _

/-- Quadrupling of the area upon doubling the radius. -/
theorem double_disk (h : ℝ) :
    volume.real (ball (0:Plane) (2*h))=4*volume.real (ball (0:Plane) h) := by
  rw [measureReal_def,measureReal_def,Measure.addHaar_ball_mul_of_pos volume _
    (by norm_num : (0:ℝ) < 2) h,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  norm_num [Plane,finrank_euclideanSpace]

/-- The full discrepancy has size at most 32 times the squared mesh
size times the squared gradient norm of the original no-slip field. -/
theorem total_cost (hu : u ∈ dir Ω) (hh : 0 < h) :
    Integrable (cost u h) (area Ω) ∧
      (∫ x, cost u h x ∂area Ω) ≤ 32*h^2*‖grad Ω u‖^2 := by
  obtain ⟨hi,he⟩ := integrated hu (2*h)
  have ht := disk_pos hh 0
  refine ⟨hi.const_mul _,?_⟩
  unfold cost
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2/volume.real (ball (0:Plane) h))).trans_eq ?_
  rw [double_disk]
  field_simp
  ring

end Mixed

end CNSAV.Domain
