import CNSAV.InballUpper
import CNSAV.PressurePair
import CNSAV.DiskMean
import CNSAV.BubbleAverage

/-! Two-sided area bounds for any cell and a mesh-independent lower bound for an edge-bubble moment. -/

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
open Fan
variable {l m r₁ : Fin 3} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Plane → ℝ} {p₀ : Plane}
open scoped Classical
variable {D : Set Plane} {I : Set (Fin n)} {i₁ i₂ i₃ : Fin n} {k₁ k₂ k₃ : Fin 3}

/-- Lower factor for each quadratic edge moment on a single cell. -/
noncomputable def minMoment (A : ℝ) := meanBubble*AffinePressure.disk/(16*A)^2

/-- The disk area is a fixed positive real number. -/
theorem disk_positive : 0 < AffinePressure.disk := disk_pos (by norm_num : (0:ℝ) < 2) 0

/-- The lower factor is positive for every admissible mesh bound. -/
theorem minMoment_pos (ha : 1 ≤ A) : 0 < minMoment A := by
  have h := zero_lt_one.trans_le ha
  have hb := meanBubble_pos
  have hd := disk_positive
  unfold minMoment
  positivity

/-- An element is contained in a disk of radius twice the mesh size. -/
theorem area_upper (hd : diam T.cell ≤ h) (hh : 0 < h) :
    volume.real (interior T.cell) ≤ AffinePressure.disk*h^2 := by
  obtain ⟨x,hx⟩ := T.open_nonempty
  have he : interior T.cell ⊆ ball x (2*h) := fun y hy => mem_ball.mpr
    (((dist_le_diam_of_mem T.compact.isBounded (interior_subset hy)
        (interior_subset hx)).trans hd).trans_lt (by linarith))
  apply (measureReal_mono he measure_ball_lt_top.ne).trans_eq
  rw [Measure.addHaar_real_ball_center,AffinePressure.disk_area hh,mul_comm]

/-- A physical inball gives a lower area estimate with the factor
needed by the cubic-bubble mean identity. -/
theorem area_lower (hs : T.Shape h A) :
    minMoment A*h^2 ≤ meanBubble*volume.real (interior T.cell) := by
  have ha := zero_lt_one.trans_le hs.one
  have hh := hs.pos
  obtain ⟨z,hz⟩ := hs.inball
  have he : 2*(h/(16*A))=h/(8*A) := by ring
  rw [← he] at hz
  have hsub := interior_maximal hz isOpen_ball
  have hm := measureReal_mono hsub ((measure_mono interior_subset).trans_lt
    (T.compact.measure_lt_top (μ := volume))).ne
  rw [Measure.addHaar_real_ball_center,AffinePressure.disk_area (by positivity)] at hm
  exact (le_of_eq (by unfold minMoment; ring)).trans
    (mul_le_mul_of_nonneg_left hm meanBubble_pos.le)

end Mixed

end CNSAV.Domain
