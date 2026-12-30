import CNSAV.DiskMean

/-! The boundary value of the averaged velocity is controlled by the same disk variation via reflection through the boundary node. -/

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

/-- If the midpoint is not in a convex open polygon, at least one
of the two symmetric points is outside. -/
theorem reflected_out (hy : y ∉ Ω.region) (hz : z ∈ Ω.region) :
    y+y-z ∉ Ω.region := by
  intro h
  have he := Ω.convex hz h (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  exact hy ((show (1/2:ℝ) • z+(1/2:ℝ) • (y+y-z)=y by module) ▸ he)

/-- The sum of the squared discrepancies at the two reflected points
pays for the zero nodal value. -/
theorem reflection_pair (u : Velocity Ω) (hy : y ∉ Ω.region) (w z : Plane) :
    ‖w‖^2 ≤ ‖w-rep u z‖^2+‖w-rep u (y+y-z)‖^2 := by
  by_cases hz : z ∈ Ω.region
  · rw [show rep u (y+y-z)=0 from indicator_of_notMem (reflected_out hy hz) _,sub_zero]
    exact le_add_of_nonneg_left (sq_nonneg _)
  rw [show rep u z=0 from indicator_of_notMem hz _,sub_zero]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- At an exterior or boundary node, use the reflected disk rather than
a trace estimate on a boundary edge of arbitrary length. -/
theorem exterior_mean (u : Velocity Ω) (h : ℝ) (hy : y ∉ Ω.region) (w : Plane) :
    volume.real (ball y h)*‖w-nodal u h y‖^2 ≤ 2*variation u h y w := by
  let f := (ball y h).indicator (fun z => ‖w-rep u z‖^2)
  let g := (ball y h).indicator (fun _ => ‖w‖^2)
  have hf : Integrable f := (discrepancy u h y w).integrable_indicator measurableSet_ball
  have hg : Integrable g := (integrableOn_const measure_ball_lt_top.ne).integrable_indicator
    measurableSet_ball
  have hi := (integrable_comp_sub_left f (y+y)).mpr hf
  have hs (z) : g z ≤ f z+f (y+y-z) := by
    by_cases hz : z ∈ ball y h
    · have he : y+y-z ∈ ball y h := by
        rw [mem_ball,dist_eq_norm,show y+y-z-y=y-z by abel,norm_sub_rev,← dist_eq_norm]
        exact hz
      simp only [g,f,indicator_of_mem hz,indicator_of_mem he]
      exact reflection_pair u hy w z
    · have hn : 0 ≤ f (y+y-z) := indicator_nonneg (fun _ _ => sq_nonneg _) _
      simpa only [g,f,indicator_of_notMem hz,zero_add] using hn
  have hh := integral_mono hg (hf.add hi) hs
  simp only [Pi.add_apply] at hh
  rw [integral_add hf hi,integral_sub_left_eq_self,← two_mul] at hh
  unfold g f at hh
  rw [integral_indicator measurableSet_ball,integral_indicator measurableSet_ball,
    setIntegral_const,smul_eq_mul] at hh
  rw [nodal_zero u h hy,sub_zero]
  exact hh

/-- Every node within one mesh diameter of x admits one common
oscillation majorant on the disk of radius 2h about x. -/
theorem common_disk (u : Velocity Ω) (hh : 0 < h) (hd : dist y x ≤ h) (w : Plane) :
    volume.real (ball y h)*‖w-nodal u h y‖^2 ≤ 2*variation u (2*h) x w := by
  have h₁ : variation u h y w ≤ variation u (2*h) x w := by
    apply setIntegral_mono_set (discrepancy _ _ _ _) (Eventually.of_forall fun _ => sq_nonneg _)
    exact Eventually.of_forall fun z hz => mem_ball.mpr ((dist_triangle z y x).trans_lt
      ((add_lt_add_of_lt_of_le (mem_ball.mp hz) hd).trans_eq (two_mul h).symm))
  by_cases hy : y ∈ Ω.region
  · have hp : 0 ≤ variation u (2*h) x w := integral_nonneg fun _ => sq_nonneg _
    exact (interior_mean u hh hy w).trans (by linarith only [h₁,hp])
  exact (exterior_mean u h hy w).trans (mul_le_mul_of_nonneg_left h₁ zero_le_two)

end Mixed

end CNSAV.Domain
