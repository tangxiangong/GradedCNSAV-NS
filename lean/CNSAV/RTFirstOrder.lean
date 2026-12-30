import CNSAV.RTPiolaMass

/-! Mesh-uniform first-order interpolation from the reference estimate and constant reproduction. -/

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

/-- Cancellation of the inverse-frame scale against the output frame
leaves a factor depending only on the original shape bound. -/
theorem physical_bound (κ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : ℝ} {T : Triangle} {f : Plane → Plane} {P : Plane → Plane →L[ℝ] Plane},
      T.Shape h κ → Continuous f → StronglyMeasurable P →
      MemLp P 2 (volume.restrict (interior T.cell)) → WeakDerivative (interior T.cell) f P →
      (∫ x in interior T.cell, ‖f x-interpolant T f x‖^2) ≤
        C*((∫ x in interior T.cell, ‖f x‖^2)+
          (κ*h)^2*(∫ x in interior T.cell, ‖P x‖^2)) := by
  obtain ⟨D,hD,hs⟩ := stability
  refine ⟨κ^4*D,by positivity,?_⟩
  intro h T f P ht hf hp hm hw
  obtain ⟨F,G,he,hg,hb⟩ := piola_mass ht hf hp hm hw
  have h₀ := hs _ F G (pulled_continuous T hf) he hg
  refine (transport_error ht hf).trans ?_
  calc
    _ ≤ (κ*h)^2*(T.jac*(D*(‖F‖^2+‖G‖^2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₀ T.jac_pos.le) (sq_nonneg _)
    _ = ((κ*h)^2*D)*(T.jac*(‖F‖^2+‖G‖^2)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (κ*h)^2*D)).trans_eq (by
      have hh := ht.pos
      field_simp)

/-- Subtract the constant chosen by the scaled oscillation estimate.
The resulting coefficient is chosen before the mesh size or the data. -/
theorem first_order (κ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : ℝ} {T : Triangle} {f : Plane → Plane} {P : Plane → Plane →L[ℝ] Plane},
      T.Shape h κ → Continuous f → StronglyMeasurable P →
      MemLp P 2 (volume.restrict (interior T.cell)) → WeakDerivative (interior T.cell) f P →
      (∫ x in interior T.cell, ‖f x-interpolant T f x‖^2) ≤
        C*h^2*(∫ x in interior T.cell, ‖P x‖^2) := by
  obtain ⟨D,hD,hb⟩ := physical_bound κ
  have hc := Increment.centerCost_nonneg simplex
  refine ⟨D*(Increment.centerCost simplex+1)*κ^2,by positivity,?_⟩
  intro h T f P ht hf hp hm hw
  obtain ⟨c,he⟩ := Increment.cell_center ht hf.measurable hp
    (mass_integrable (compact_mass T.compact hf)) (mass_integrable hm) hw
  have hw' : WeakDerivative (interior T.cell) (fun x => f x-c) P := by
    simpa using subtract_affine hf hm hw c 0
  have ha := hb ht (hf.sub (continuous_const (y := c))) hp hm hw'
  have eq (x) : (f x-c)-interpolant T (fun x => f x-c) x=f x-interpolant T f x := by
    simpa using physical_residual T hf c 0 x
  simp_rw [eq] at ha
  refine ha.trans ((mul_le_mul_of_nonneg_left (add_le_add he le_rfl) hD).trans_eq ?_)
  ring

end Raviart

end CNSAV.Domain
