import CNSAV.PlaneMass
import CNSAV.MixedWeights
import Mathlib.Analysis.Convex.Integral

/-! Nodal disk averages with the exterior value fixed to zero for a no-slip field. -/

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
open scoped Classical

/-- The local quadratic discrepancy of one constant from the zero extension. -/
noncomputable def variation (u : Velocity Ω) (h : ℝ) (y w : Plane) :=
  ∫ z in ball y h, ‖w-rep u z‖^2

/-- The averaged data vanish outside the open polygon, including boundary vertices. -/
noncomputable def nodal (u : Velocity Ω) (h : ℝ) (y : Plane) : Plane :=
  if y ∈ Ω.region then ⨍ z in ball y h, rep u z else 0

/-- Zero exterior values, needed for conformity in the Dirichlet graph. -/
theorem nodal_zero (u : Velocity Ω) (h : ℝ) (hy : y ∉ Ω.region) : nodal u h y=0 :=
  if_neg hy

/-- Finiteness on any disk follows from the zero extension in L². -/
theorem discrepancy (u : Velocity Ω) (h : ℝ) (y w : Plane) :
    IntegrableOn (fun z => ‖w-rep u z‖^2) (ball y h) := by
  letI : IsFiniteMeasure (volume.restrict (ball y h)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  exact mass_integrable ((memLp_const w).sub ((rep_mem u).mono_measure Measure.restrict_le_self))

/-- Area is positive for every disk of positive radius. -/
theorem disk_pos (hh : 0 < h) (y : Plane) : 0 < volume.real (ball y h) :=
  ENNReal.toReal_pos (isOpen_ball.measure_pos volume (nonempty_ball.mpr hh)).ne'
    measure_ball_lt_top.ne

/-- Jensen's inequality for the interior average, without evaluating
the H¹ velocity at the node itself. -/
theorem interior_mean (u : Velocity Ω) (hh : 0 < h) (hy : y ∈ Ω.region) (w : Plane) :
    volume.real (ball y h)*‖w-nodal u h y‖^2 ≤ variation u h y w := by
  have hm := disk_pos hh y
  have hc : ConvexOn ℝ univ (fun z : Plane => ‖z‖^2) :=
    convexOn_univ_norm.pow (fun _ _ => norm_nonneg _) 2
  have hi : IntegrableOn (fun _ => w) (ball y h) := integrableOn_const measure_ball_lt_top.ne
  have hj : IntegrableOn (rep u) (ball y h) := (rep_integrable _).integrableOn
  have h₀ := (isOpen_ball.measure_pos volume (nonempty_ball.mpr hh : (ball y h).Nonempty)).ne'
  have he := hc.map_set_average_le (by fun_prop) isClosed_univ h₀ measure_ball_lt_top.ne
    (f := fun z => w-rep u z) (Eventually.of_forall fun _ => mem_univ _) (hi.sub hj)
    (discrepancy u h y w)
  rw [nodal,if_pos hy,← le_inv_mul_iff₀ hm]
  rw [setAverage_eq,setAverage_eq,smul_eq_mul,integral_sub hi hj,setIntegral_const,smul_sub,
    inv_smul_smul₀ hm.ne'] at he
  rw [setAverage_eq]
  exact he

end Mixed

end CNSAV.Domain
