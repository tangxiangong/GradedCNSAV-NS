import CNSAV.RTFirstOrder
import CNSAV.VertexSlope

/-! Two orders of the physical RT₁ error for a gradient stored in Frobenius coordinates. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace Raviart
variable {x y z v w : Plane} {f g : Plane → Plane} {T : Triangle}
    {i j : Fin 3} {s t a b c M : ℝ} {φ ψ : Plane → ℝ}
    {n : ℕ} {h A κ : ℝ} {mesh : Triangulation Ω n h A}
variable {d e : Fin 3 → ℝ × ℝ} {L : Plane →L[ℝ] Plane}
variable {F : Whole Plane} {G : Whole (Plane →L[ℝ] Plane)} {B : Radii simplex}
    {P Q : Plane → Plane →L[ℝ] Plane}
variable {p : Plane → Tensor} {H : Plane → Plane →L[ℝ] Tensor}
    {u : Velocity Ω} {l : Fin n}

/-- A matrix representative of the derivative controls the operator norm
pointwise, in particular on each physical element. -/
theorem matrix_mass (hp : StronglyMeasurable p)
    (hm : MemLp p 2 (volume.restrict (interior T.cell))) :
    StronglyMeasurable (fun x => action.flip (p x)) ∧
    MemLp (fun x => action.flip (p x)) 2 (volume.restrict (interior T.cell)) ∧
    (∫ x in interior T.cell, ‖action.flip (p x)‖^2) ≤ ∫ x in interior T.cell, ‖p x‖^2 := by
  have he (x) : ‖action.flip (p x)‖ ≤ ‖p x‖ :=
    (action.flip.le_opNorm _).trans ((mul_le_mul_of_nonneg_right
      Vertex.action_bound (norm_nonneg _)).trans_eq (one_mul _))
  have hs := action.flip.continuous.comp_stronglyMeasurable hp
  have hi : MemLp (fun x => action.flip (p x)) 2 (volume.restrict (interior T.cell)) :=
    hm.of_le hs.aestronglyMeasurable (Eventually.of_forall he)
  exact ⟨hs,hi,integral_mono (mass_integrable hi) (mass_integrable hm)
    (fun x => pow_le_pow_left₀ (norm_nonneg _) (he x) _)⟩

/-- The first-order estimate for matrix-valued weak gradients. -/
theorem matrix_first (κ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : ℝ} {T : Triangle} {f : Plane → Plane} {p : Plane → Tensor},
      T.Shape h κ → Continuous f → StronglyMeasurable p →
      MemLp p 2 (volume.restrict (interior T.cell)) →
      WeakDerivative (interior T.cell) f (fun x => action.flip (p x)) →
      (∫ x in interior T.cell, ‖f x-interpolant T f x‖^2) ≤
        C*h^2*(∫ x in interior T.cell, ‖p x‖^2) := by
  obtain ⟨C,hC,h⟩ := first_order κ
  refine ⟨C,hC,?_⟩
  intro h₀ T f p ht hf hp hm hw
  obtain ⟨hs,hi,he⟩ := matrix_mass hp hm
  exact (h ht hf hs hi hw).trans (mul_le_mul_of_nonneg_left he (by positivity))

/-- Approximate the matrix gradient by a constant and subtract the corresponding
affine field. Its interpolation error vanishes, leaving two scale factors in L². -/
theorem matrix_second (κ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : ℝ} {T : Triangle} {f : Plane → Plane} {p : Plane → Tensor},
      T.Shape h κ → Continuous f → StronglyMeasurable p →
      MemLp p 2 (volume.restrict (interior T.cell)) →
      WeakDerivative (interior T.cell) f (fun x => action.flip (p x)) →
      ∀ {H : Plane → Plane →L[ℝ] Tensor}, StronglyMeasurable H →
      MemLp H 2 (volume.restrict (interior T.cell)) →
      WeakDerivative (interior T.cell) p H →
      (∫ x in interior T.cell, ‖f x-interpolant T f x‖^2) ≤
        C*(h^2)^2*(∫ x in interior T.cell, ‖H x‖^2) := by
  obtain ⟨C,hC,h⟩ := matrix_first κ
  have hc := Increment.centerCost_nonneg simplex
  refine ⟨C*Increment.centerCost simplex*κ^2,by positivity,?_⟩
  intro a T f p ht hf hp hm hw H hs hi hh
  obtain ⟨c,he⟩ := Increment.cell_center ht hp.measurable hs
    (mass_integrable hm) (mass_integrable hi) hh
  have hd := subtract_affine hf (matrix_mass hp hm).2.1 hw 0 (action.flip c)
  have hd' : WeakDerivative (interior T.cell) (fun x => f x-action.flip c x)
      (fun x => action.flip (p x-c)) := by
    simp only [map_sub]
    simpa using hd
  have hj : MemLp (fun x => p x-c) 2 (volume.restrict (interior T.cell)) :=
    hm.sub (compact_mass T.compact (continuous_const (y := c)))
  have ha := h ht (hf.sub (action.flip c).continuous) (hp.sub stronglyMeasurable_const) hj hd'
  have eq (x) : (f x-action.flip c x)-interpolant T (fun x => f x-action.flip c x) x=
      f x-interpolant T f x := by simpa using physical_residual T hf 0 (action.flip c) x
  simp_rw [eq] at ha
  refine ha.trans ((mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ C*a^2)).trans_eq ?_)
  ring

end Raviart

end CNSAV.Domain
