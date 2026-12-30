import CNSAV.PressureOscillation

/-! Total cost of the physical pairs within two mesh diameters by slicing in displacement coordinates. -/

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

/-- Absolute area of the displacement disk at unit mesh size. -/
noncomputable def disk := volume.real (ball (0:Plane) 2)

/-- The displacement cutoff has the exact two-dimensional scaling. -/
theorem disk_area (hh : 0 < h) : volume.real (ball (0:Plane) (2*h))=h^2*disk := by
  rw [mul_comm (2:ℝ),measureReal_def,Measure.addHaar_ball_mul_of_pos volume _ hh,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  simp [disk,Plane,finrank_euclideanSpace,measureReal_def]

/-- Absolute integrability for the full displacement integral from
a Sobolev function, retaining the cutoff and both endpoints. -/
theorem near_prod (hp : p ∈ scalarFirst Ω false) (h : ℝ) :
    Integrable (Function.uncurry (fun z x => near Ω h (spread Ω ℝ p) x (x+z)))
      (volume.prod (area Ω)) := by
  let X := spread Ω ℝ p
  let S := {w : Plane × Plane | w.2+w.1 ∈ Ω.region ∧ dist (w.2+w.1) w.2 < 2*h}
  have hs : MeasurableSet S := (Ω.isOpen.measurableSet.preimage
    (measurable_snd.add measurable_fst)).inter
      (measurableSet_lt ((measurable_snd.add measurable_fst).dist measurable_snd)
        measurable_const)
  let F := Function.uncurry (fun z x => near Ω h X x (x+z))
  have he : F=S.indicator (fun w => ‖X w.2-X (w.2+w.1)‖^2) := by
    funext w
    simp only [F,Function.uncurry,near]
    by_cases hw : w ∈ S
    · rw [indicator_of_mem hw,indicator_of_mem
        (show w.2+w.1 ∈ Ω.region ∩ ball w.2 (2*h) from hw)]
    · rw [indicator_of_notMem hw,indicator_of_notMem
        (show w.2+w.1 ∉ Ω.region ∩ ball w.2 (2*h) from hw)]
  have hm : StronglyMeasurable F := by
    rw [he]
    have m := Lp.stronglyMeasurable X
    exact (((m.comp_measurable measurable_snd).sub
      (m.comp_measurable (measurable_snd.add measurable_fst))).norm.pow _).indicator hs
  have hi : Integrable ((ball (0:Plane) (2*h)).indicator
      (fun _ => (2*h)^2*‖gradQ Ω p‖^2)) volume :=
    (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall fun z => (near_slice hp h z).1,
    hi.mono' hm.norm.integral_prod_right'.aestronglyMeasurable ?_⟩
  filter_upwards with z
  change ‖∫ x, ‖near Ω h X x (x+z)‖ ∂area Ω‖ ≤ _
  simp only [Real.norm_of_nonneg (near_nonneg _ _ _ _ _)]
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => near_nonneg _ _ _ _ _)]
  exact (near_slice hp h z).2

/-- A single integral majorizes the vertex errors at each base point,
so the global estimate carries no overlap or mesh cardinality factor. -/
theorem near_cost (hp : p ∈ scalarFirst Ω false) (hh : 0 < h) :
    Integrable (fun x => ∫ y, near Ω h (spread Ω ℝ p) x y) (area Ω) ∧
      (∫ x, ∫ y, near Ω h (spread Ω ℝ p) x y ∂volume ∂area Ω) ≤
        h^2*disk*((2*h)^2*‖gradQ Ω p‖^2) := by
  let X := spread Ω ℝ p
  have he : (fun x => ∫ y, near Ω h X x y)=(fun x => ∫ z, near Ω h X x (x+z)) :=
    funext fun x => (integral_add_left_eq_self (near Ω h X x) x).symm
  have hi := near_prod hp h
  have hj : Integrable ((ball (0:Plane) (2*h)).indicator
      (fun _ => (2*h)^2*‖gradQ Ω p‖^2)) volume :=
    (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
  have hm := integral_mono hi.integral_prod_left hj (fun z => (near_slice hp h z).2)
  rw [integral_indicator measurableSet_ball,setIntegral_const,smul_eq_mul,disk_area hh] at hm
  unfold X at he
  rw [he]
  exact ⟨hi.integral_prod_right,(integral_integral_swap hi).ge.trans hm⟩

end AffinePressure

end CNSAV.Domain
