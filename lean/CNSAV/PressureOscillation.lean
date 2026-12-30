import CNSAV.PressureDifferential
import CNSAV.LocalTranslations

/-! A local pairwise oscillation bound on the exact translated overlap of the original polygon. -/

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
open Increment

/-- Squared oscillation at distance less than 2h, retaining both
arguments in the polygon when x is integrated against the physical measure. -/
noncomputable def near (Ω : Polygon) (h : ℝ) (X : Whole ℝ) (x : Plane) :=
  (Ω.region ∩ ball x (2*h)).indicator (fun y => ‖X x-X y‖^2)

/-- The local integrand is nonnegative. -/
theorem near_nonneg (Ω : Polygon) (h : ℝ) (X : Whole ℝ) (x y : Plane) :
    0 ≤ near Ω h X x y := indicator_nonneg (fun _ _ => sq_nonneg _) _

/-- As a function of the second point, every slice is integrable. -/
theorem near_integrable (Ω : Polygon) (h : ℝ) (X : Whole ℝ) (x : Plane) :
    Integrable (near Ω h X x) := by
  have hm := (memLp_const (X x) (p := 2) (μ := area Ω)).sub (restrict_mem Ω X)
  have hi : IntegrableOn (fun y => ‖X x-X y‖^2) Ω.region := mass_integrable hm
  exact (hi.mono_set inter_subset_left).integrable_indicator
    (Ω.isOpen.measurableSet.inter measurableSet_ball)

/-- In displacement coordinates the cutoff depends only on z,
and the remaining support condition is membership of the far endpoint. -/
theorem near_shift (Ω : Polygon) (h : ℝ) (X : Whole ℝ) (x z : Plane) :
    near Ω h X x (x+z)=(ball (0:Plane) (2*h)).indicator
      (fun w => Ω.region.indicator (fun y => ‖X x-X y‖^2) (x+w)) z := by
  have he : x+z ∈ ball x (2*h) ↔ z ∈ ball (0:Plane) (2*h) := by
    simp [mem_ball,dist_eq_norm]
  by_cases hz : z ∈ ball (0:Plane) (2*h)
  · simp only [near,indicator_of_mem hz]
    by_cases hu : x+z ∈ Ω.region
    · simp [hu,he.mpr hz]
    · simp [hu]
  · rw [near,indicator_of_notMem hz,indicator_of_notMem
      (fun h => hz (he.mp h.2))]

/-- Integrating in the base point at a fixed displacement costs
only its squared length and the ordinary scalar gradient. -/
theorem near_slice (hp : p ∈ scalarFirst Ω false) (h : ℝ) (z : Plane) :
    Integrable (fun x => near Ω h (spread Ω ℝ p) x (x+z)) (area Ω) ∧
    (∫ x, near Ω h (spread Ω ℝ p) x (x+z) ∂area Ω) ≤
      (ball (0:Plane) (2*h)).indicator (fun _ => (2*h)^2*‖gradQ Ω p‖^2) z := by
  let X := spread Ω ℝ p
  let U := (fun x => x+z) ⁻¹' Ω.region
  have hm : MeasurableSet U := Ω.isOpen.measurableSet.preimage (measurable_id.add_const z)
  simp_rw [near_shift]
  by_cases hz : z ∈ ball (0:Plane) (2*h)
  · obtain ⟨B⟩ := Ω.radii
    obtain ⟨hi,hb⟩ := from_weak B (slope_weak hp) z
    have he : (fun x => Ω.region.indicator (fun y => ‖X x-X y‖^2) (x+z)) =
        U.indicator (fun x => ‖X x-X (x+z)‖^2) := by
      ext x
      by_cases hu : x+z ∈ Ω.region <;> simp [U,hu]
    have hm' : (area Ω).restrict U=volume.restrict (overlap Ω z) := by
      rw [area,Measure.restrict_restrict hm,inter_comm]
      rfl
    change Integrable (fun x => (ball (0:Plane) (2*h)).indicator
      (fun w => Ω.region.indicator (fun y => ‖X x-X y‖^2) (x+w)) z) _ ∧ _
    simp only [indicator_of_mem hz]
    change Integrable (fun x => Ω.region.indicator (fun y => ‖X x-X y‖^2) (x+z)) _ ∧
      (∫ x, Ω.region.indicator (fun y => ‖X x-X y‖^2) (x+z) ∂area Ω) ≤ _
    rw [he,integrable_indicator_iff hm,IntegrableOn,hm',integral_indicator hm,hm']
    rw [mem_ball,dist_zero_right] at hz
    rw [slope_norm] at hb
    exact ⟨hi,hb.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hz.le _) (sq_nonneg _))⟩
  · simp only [indicator_of_notMem hz,integral_zero,le_refl,and_true]
    exact integrable_zero _ _ _

end AffinePressure

end CNSAV.Domain
